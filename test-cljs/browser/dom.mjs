import assert from 'node:assert/strict'
import { spawn } from 'node:child_process'
import { once } from 'node:events'
import { mkdtemp, readFile, rm } from 'node:fs/promises'
import { createServer } from 'node:http'
import { join } from 'node:path'

const bundle = await readFile('target/dom-browser/main.js')
const deepLink = '/workspace/alpha?tab=feed'
const server = createServer((req, res) => {
  if (req.url === '/main.js') {
    res.writeHead(200, { 'Content-Type': 'text/javascript' })
    res.end(bundle)
  } else {
    res.writeHead(200, { 'Content-Type': 'text/html' })
    res.end('<!doctype html><meta charset="utf-8"><div id="app"></div><script src="/main.js"></script>')
  }
})
const profile = await mkdtemp(join(process.cwd(), 'target/dom-browser/chromium-'))
const pending = new Map()
const errors = []
let chrome, socket, timer, stderr = '', id = 0, loaded
const deadline = new Promise((_, reject) => {
  timer = setTimeout(() => reject(new Error('Chromium acceptance exceeded 90 seconds')), 90_000)
})

function send(method, params = {}) {
  return new Promise((resolve, reject) => {
    const command = ++id
    pending.set(command, { resolve, reject })
    socket.send(JSON.stringify({ id: command, method, params }))
  })
}

async function page(fn, ...args) {
  const response = await send('Runtime.evaluate', {
    expression: `(${fn})(...${JSON.stringify(args)})`,
    awaitPromise: true,
    returnByValue: true,
  })
  if (response.exceptionDetails) {
    throw new Error(response.exceptionDetails.exception?.description ?? response.exceptionDetails.text)
  }
  return response.result.value
}

async function run() {
  server.listen(0, '127.0.0.1')
  await once(server, 'listening')
  const origin = `http://127.0.0.1:${server.address().port}`
  const chromeArgs = [
    '--headless', '--disable-gpu', '--disable-background-networking',
    '--disable-dev-shm-usage', '--no-first-run', '--remote-debugging-port=0',
    `--user-data-dir=${profile}`, 'about:blank',
  ]
  const port = await new Promise((resolve, reject) => {
    const launch = (binary) => {
      chrome = spawn(binary, chromeArgs, { stdio: ['ignore', 'ignore', 'pipe'] })
      chrome.on('error', error => {
        if (error.code === 'ENOENT' && !process.env.CHROMIUM && binary === 'chromium') {
          launch('chromium-browser')
        } else {
          reject(error)
        }
      })
      chrome.stderr.on('data', data => {
        stderr += data.toString()
        const match = stderr.match(/DevTools listening on ws:\/\/127\.0\.0\.1:(\d+)/)
        if (match) resolve(match[1])
      })
      chrome.once('exit', code => reject(new Error(`Chromium exited with status ${code}\n${stderr}`)))
    }
    launch(process.env.CHROMIUM ?? 'chromium')
  })
  const tabs = await (await fetch(`http://127.0.0.1:${port}/json/list`, {
    signal: AbortSignal.timeout(5_000),
  })).json()
  socket = new WebSocket(tabs.find(tab => tab.type === 'page').webSocketDebuggerUrl)
  await new Promise((resolve, reject) => {
    socket.onopen = resolve
    socket.onerror = reject
  })
  socket.onmessage = ({ data }) => {
    const message = JSON.parse(data)
    const request = pending.get(message.id)
    if (request) {
      pending.delete(message.id)
      if (message.error) request.reject(new Error(JSON.stringify(message.error)))
      else request.resolve(message.result)
    }
    if (message.method === 'Runtime.exceptionThrown') {
      errors.push(message.params.exceptionDetails.exception?.description ?? message.params.exceptionDetails.text)
    }
    if (message.method === 'Runtime.consoleAPICalled' && message.params.type === 'error') {
      errors.push(message.params.args.map(arg => arg.value ?? arg.description).join(' '))
    }
    if (message.method === 'Page.loadEventFired') loaded?.()
  }
  await send('Runtime.enable')
  await send('Page.enable')
  const load = new Promise(resolve => { loaded = resolve })
  const navigation = await send('Page.navigate', { url: origin + deepLink })
  assert.equal(navigation.errorText, undefined)
  await load

  // Install reusable browser assertions once. All waits use a condition and
  // a deadline. The CDP input commands below drive Chromium's editing path.
  await page(async () => {
    const wait = async (label, ready) => {
      const end = performance.now() + 12_000
      while (!ready()) {
        if (performance.now() > end) throw new Error(`Timed out waiting for ${label}`)
        const overlay = document.querySelector('[data-spindel-render-error]')
        if (overlay) throw new Error(overlay.textContent)
        await new Promise(requestAnimationFrame)
      }
    }
    const check = (condition, label) => {
      if (!condition) throw new Error(label)
    }
    await wait('advanced bundle', () => window.spindelDomAcceptance)
    const listeners = new Map([['popstate', new Set()], ['spindel-reload-probe', new Set()]])
    const add = window.addEventListener
    const remove = window.removeEventListener
    window.addEventListener = function (type, listener, options) {
      listeners.get(type)?.add(listener)
      return add.call(this, type, listener, options)
    }
    window.removeEventListener = function (type, listener, options) {
      listeners.get(type)?.delete(listener)
      return remove.call(this, type, listener, options)
    }
    window.acceptance = { wait, check, listeners, app: window.spindelDomAcceptance }
  })

  await page(async () => {
    const { app, wait, check } = window.acceptance
    const rows = app.mountRows()
    const list = () => Array.from(document.querySelectorAll('li'))
    await wait('1,000 rows', () => list().length === 1000)
    const nodes = list()
    let order = nodes.map((_, i) => i)
    const verify = (counts) => {
      const current = list()
      check(current.length === 1000, 'row count')
      check(order.every((id, index) => current[index] === nodes[id] &&
                 current[index].dataset.id === String(id)), 'row order and DOM identity')
      check(rows.runs().every((n, id) => n === (counts.get(id) ?? 1)), 'item rerun counts')
    }
    async function commit(label, update) {
      const revision = rows.revision()
      update()
      await wait(label, () => rows.revision() > revision)
    }
    function rotate(n) { order = [...order.slice(n), ...order.slice(0, n)] }
    verify(new Map())
    await commit('reverse', () => rows.reverse())
    order.reverse()
    verify(new Map())
    await commit('rotate', () => rows.rotate(137))
    rotate(137)
    await commit('replace record', () => rows.replace(277))
    const replaced = order[277]
    const counts = new Map([[replaced, 2]])
    check(nodes[replaced].textContent === 'replaced record', 'replacement data committed')
    verify(counts)
    window.acceptance.rows = rows
    window.acceptance.verifyInputUpdate = () => { rotate(5); verify(counts) }
    const input = document.querySelector('#edit')
    input.focus()
    input.setSelectionRange(1, 3)
    input.addEventListener('input', () => { window.acceptance.nativeEdit = input.value },
                           { capture: true, once: true })
  })
  console.log('PASS keyed rows: reverse, rotate, replace, identity and reruns')

  await send('Input.insertText', { text: 'x' })
  await page(async () => {
    const { wait, check, rows } = window.acceptance
    const input = document.querySelector('#edit')
    await wait('rejected text restored', () => input.value === '12345')
    check(window.acceptance.nativeEdit === '1x45', 'Chromium inserted the rejected edit')
    check(document.activeElement === input, 'input still focused after rejection')
    input.setSelectionRange(1, 3)
    window.acceptance.inputRevision = rows.revision()
  })
  await send('Input.insertText', { text: '9' })
  await page(async () => {
    const { wait, check, rows, inputRevision, verifyInputUpdate } = window.acceptance
    const input = document.querySelector('#edit')
    await wait('accepted edit and list update', () => rows.revision() > inputRevision)
    check(input.value === '1945', 'accepted replacement')
    check(document.activeElement === input && input.selectionStart === 2 && input.selectionEnd === 2,
          'accepted edit kept the browser caret through the list commit')
    verifyInputUpdate()
    rows.close()
  })
  console.log('PASS controlled input: rejected edit and accepted caret during keyed update')

  await page(async () => {
    const { app, wait, check } = window.acceptance
    const widgets = app.mountWidgets()
    const all = () => [...document.querySelectorAll('.widget')]
    await wait('foreign widget setup', () => all().length === 2)
    const [left, right] = all()
    const editor = right.querySelector('textarea')
    editor.setSelectionRange(1, 4)
    widgets.reverse()
    await wait('foreign widget reorder', () => all()[0] === right)
    check(all()[1] === left && right.querySelector('textarea') === editor, 'widget identities after move')
    check(editor.selectionStart === 1 && editor.selectionEnd === 4, 'foreign editor selection after move')
    check(Object.keys(widgets.destroyed()).length === 0, 'moves preserve instances')
    widgets.switch()
    await wait('foreign widget branch change', () => all()[1]?.dataset.instance === 'left:b')
    const replacement = all()[1]
    check(all()[0] === right && replacement !== left && !left.isConnected, 'only changed key replaced')
    check(widgets.destroyed()['left:a'] === 1, 'old widget destroyed once')
    const frame = right.parentElement
    widgets.closeDuringSetup()
    await wait('close during deferred setup', () => widgets.events().includes('cleanup'))
    check(all().length === 0 && !frame.isConnected, 'view detached')
    widgets.releaseSetup()
    await wait('released setup completed', () => widgets.events().includes('settled'))
    check(!replacement.hasAttribute('data-late-write'), 'cancelled setup did not mutate detached widget')
    check(widgets.events().join(',') === 'setup,cleanup,settled', 'setup and cleanup each ran once')
    const destroyed = widgets.destroyed()
    check(Object.keys(destroyed).length === 3 &&
          ['left:a', 'left:b', 'right:a'].every(key => destroyed[key] === 1), 'all destructors ran exactly once')
    widgets.close()
  })
  console.log('PASS foreign widgets: reorder, key change and teardown during deferred setup')

  await page(async (initial) => {
    const { app, wait, check, listeners } = window.acceptance
    const count = () => listeners.get('popstate').size
    const path = () => location.pathname + location.search
    const state = (url, label) => path() === url && document.querySelector('#route')?.textContent === label
    const length = history.length
    let mounted = app.mountRouter()
    await wait('deep link', () => state(initial, 'alpha:feed'))
    check(count() === 1 && history.length === length, 'one popstate listener on deep link')
    const link = document.querySelector('#next')
    check(link.getAttribute('href') === '/workspace/beta', 'anchor has a real href')
    let intercepted
    link.parentElement.addEventListener('click', event => {
      intercepted = event.defaultPrevented
      event.preventDefault()
    }, { once: true })
    link.dispatchEvent(new MouseEvent('click', { button: 1, bubbles: true, cancelable: true }))
    check(intercepted === false && history.length === length && state(initial, 'alpha:feed'),
          'middle click is left to the browser')
    link.click()
    await wait('router push', () => state('/workspace/beta', 'beta:'))
    check(history.length === length + 1, 'push creates one history entry')
    mounted.replace()
    await wait('passive replace', () => state('/workspace/beta?tab=settings', 'beta:settings'))
    check(history.length === length + 1, 'replace keeps history length')
    history.back()
    await wait('Back', () => state(initial, 'alpha:feed'))
    history.forward()
    await wait('Forward', () => state('/workspace/beta?tab=settings', 'beta:settings'))
    check(history.length === length + 1 && count() === 1, 'traversal preserves history and listener count')
    mounted.close()
    check(count() === 0 && !document.querySelector('#route'), 'unmount removed view and listener')
    mounted = app.mountRouter()
    await wait('remount from current URL', () => state('/workspace/beta?tab=settings', 'beta:settings'))
    check(count() === 1 && history.length === length + 1, 'remount creates only one listener')
    mounted.close()
    check(count() === 0, 'remount listener removed')
  }, deepLink)
  console.log('PASS router: deep link, push, replace, Back, Forward and remount')

  await page(async () => {
    const { app, wait, check, listeners } = window.acceptance
    const count = () => listeners.get('spindel-reload-probe').size
    const dispatch = () => window.dispatchEvent(new Event('spindel-reload-probe'))
    const container = document.querySelector('#app')
    for (let cycle = 0; cycle < 2; cycle++) {
      const first = app.mountReload(`initial ${cycle}`)
      await wait('initial root', () => container.textContent === `initial ${cycle}`)
      check(count() === 1, 'mount installed one global handler')
      dispatch()
      first.begin()
      await wait('old render suspended', first.started)
      first.unmount()
      check(count() === 0 && !container.firstChild, 'unmount removed the old handler and frame')
      const replacement = app.mountReload(`replacement ${cycle}`)
      await wait('replacement root', () => container.textContent === `replacement ${cycle}`)
      const node = container.firstChild
      const mutations = []
      const observer = new MutationObserver(records => mutations.push(...records))
      observer.observe(container, { subtree: true, childList: true, characterData: true, attributes: true })
      first.release()
      await wait('withdrawn world quiescence', first.idle)
      await new Promise(requestAnimationFrame)
      observer.disconnect()
      dispatch()
      check(first.calls() === 1 && replacement.calls() === 1 && count() === 1, 'only the live handler receives events')
      check(mutations.length === 0 && container.firstChild === node &&
            container.textContent === `replacement ${cycle}`, 'no late commit into reused container')
      first.close()
      replacement.close()
      check(count() === 0 && !container.firstChild, 'final unmount clears the handler and frame')
    }
  })
  console.log('PASS root lifecycle: two reloads, no leaked handlers or late commits')
  assert.deepEqual(errors, [])
  console.log((await send('Browser.getVersion')).product, 'advanced browser acceptance passed')
}

try {
  await Promise.race([run(), deadline])
} finally {
  clearTimeout(timer)
  socket?.close()
  if (chrome?.pid && chrome.exitCode === null && chrome.signalCode === null) {
    chrome.kill()
    await Promise.race([once(chrome, 'exit'), new Promise(resolve => setTimeout(resolve, 2_000))])
  }
  server.closeAllConnections()
  server.close()
  await rm(profile, { force: true, recursive: true })
}
