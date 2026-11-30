// node dev/scripts/profile-reactive.cjs <compiled-benchmark.js> <output-prefix>
// Select one engine/graph with SPINDEL_COMPARE_* environment variables.
//
// Default mode profiles the whole program (CPU and heap sampling), including
// setup and warmup; use unprofiled runs for throughput comparisons.
//
// SPINDEL_PROFILE_WINDOW=measured: heap sampling only, started and stopped by
// the benchmark inside each already-warmed measured update window through
// globalThis.__spindelProfile.{start,stop}(label). The in-process inspector
// session answers synchronously, so sampling covers exactly the window. Each
// window writes <output-prefix>-<label>.heapprofile and stop() returns
// {bytes, samples, interval, collected, file}; <output-prefix>.windows.json
// lists every window. SPINDEL_PROFILE_INTERVAL sets the sampling interval in
// bytes (default 16384).
//
// Allocation samples include collected objects, not just survivors:
// https://chromedevtools.github.io/devtools-protocol/tot/HeapProfiler/#method-startSampling
const { Session } = require('node:inspector');
const fs = require('node:fs');
const path = require('node:path');

const interval = parseInt(process.env.SPINDEL_PROFILE_INTERVAL || '16384', 10);
const samplingParams = {
  samplingInterval: interval,
  includeObjectsCollectedByMajorGC: true,
  includeObjectsCollectedByMinorGC: true
};

function syncPost(session, method, params = {}) {
  let done = false, error = null, result = null;
  session.post(method, params, (e, r) => { done = true; error = e; result = r; });
  if (!done) throw new Error(`inspector ${method} did not answer synchronously`);
  if (error) throw error;
  return result;
}

function selfBytes(node) {
  return node.selfSize + (node.children || []).reduce((sum, child) => sum + selfBytes(child), 0);
}

function measuredWindow(program, output) {
  const session = new Session();
  session.connect();
  const windows = [];
  let active = null;
  globalThis.__spindelProfile = {
    start(label) {
      if (active) throw new Error(`profile window ${active} still open`);
      active = label;
      syncPost(session, 'HeapProfiler.enable');
      syncPost(session, 'HeapProfiler.startSampling', samplingParams);
    },
    stop(label) {
      if (active !== label) throw new Error(`profile window ${label} is not open (${active})`);
      const { profile } = syncPost(session, 'HeapProfiler.stopSampling');
      active = null;
      const file = `${output}-${label}.heapprofile`;
      fs.writeFileSync(file, JSON.stringify(profile));
      const summary = {
        label, bytes: selfBytes(profile.head), samples: profile.samples.length,
        interval, collected: true, file
      };
      windows.push(summary);
      return summary;
    }
  };
  process.env.SPINDEL_COMPARE_PROFILED = '1';
  try {
    require(path.resolve(program));
  } finally {
    fs.writeFileSync(`${output}.windows.json`, JSON.stringify({
      program: path.resolve(program), versions: process.versions,
      scope: 'measured update windows only (after completed warmup)',
      sampling: samplingParams, windows,
      settings: Object.fromEntries(Object.entries(process.env)
        .filter(([key]) => key.startsWith('SPINDEL_COMPARE_')))
    }, null, 2));
    session.disconnect();
  }
}

async function wholeProgram(program, output) {
  const session = new Session();
  const post = (method, params = {}) => new Promise((resolve, reject) =>
    session.post(method, params, (error, result) => error ? reject(error) : resolve(result)));
  session.connect();
  try {
    await post('Profiler.enable');
    await post('Profiler.start');
    await post('HeapProfiler.startSampling', samplingParams);
    process.env.SPINDEL_COMPARE_PROFILED = '1';
    try {
      require(path.resolve(program));
    } finally {
      const heap = await post('HeapProfiler.stopSampling');
      const cpu = await post('Profiler.stop');
      fs.writeFileSync(`${output}.heapprofile`, JSON.stringify(heap.profile));
      fs.writeFileSync(`${output}.cpuprofile`, JSON.stringify(cpu.profile));
      fs.writeFileSync(`${output}.meta.json`, JSON.stringify({
        program: path.resolve(program), versions: process.versions,
        scope: 'module initialization, setup, warmup and measured updates',
        sampling: samplingParams,
        settings: Object.fromEntries(Object.entries(process.env)
          .filter(([key]) => key.startsWith('SPINDEL_COMPARE_')))
      }, null, 2));
    }
  } finally {
    session.disconnect();
  }
}

const [program, output] = process.argv.slice(2);
if (!program || !output) throw new Error('Expected benchmark path and output prefix');
if (process.env.SPINDEL_PROFILE_WINDOW === 'measured') {
  try { measuredWindow(program, output); } catch (error) { console.error(error); process.exitCode = 1; }
} else {
  wholeProgram(program, output).catch(error => { console.error(error); process.exitCode = 1; });
}
