const {JSDOM}=require('jsdom')
const [bundle, version, workload, profile='plain']=process.argv.slice(2)
const dom=new JSDOM('<main></main>')
global.document=dom.window.document
global.window=dom.window
const api=require(bundle)
const n=workload==='toggle'?100:1000
const target=document.querySelector('main')
const samples=[]
function change(action,ready){
  return new Promise((resolve,reject)=>{
    const t=performance.now()
    const timer=setTimeout(()=>{obs.disconnect();reject(Error('commit timed out; rows='+target.querySelectorAll('li').length))},60000)
    const obs=new dom.window.MutationObserver(()=>{
      if(!ready())return
      const elapsed=performance.now()-t
      obs.disconnect();clearTimeout(timer);resolve(elapsed)
    })
    obs.observe(target,{childList:true,attributes:true,subtree:true,characterData:true})
    try{action()}catch(e){obs.disconnect();clearTimeout(timer);reject(e)}
  })
}
;(async()=>{
  if(profile==='profile')api.profile()
  let ctl
  await change(()=>ctl=api.mount(version,workload,target),()=>target.querySelector('ul')?.childElementCount===n)
  const ul=target.firstElementChild
  const nodes=Array.from(ul.children)
  if(nodes.some((el,i)=>el.dataset.id!==String(i+1)))throw Error('initial IDs')
  for(let i=0;i<18;i++){
    if(process.send){
      const advance=new Promise(resolve=>process.once('message',resolve))
      process.send({ready:i})
      await advance
    }
    const next=(i+1)%2
    for (const k of Object.keys(api.counters))api.counters[k]=0
    const ms=await change(()=>ctl.update(next),()=>workload==='toggle'?nodes[49].className===(next?'done':'open'):ul.firstElementChild.dataset.id===String(next?n:1))
    const after=Array.from(ul.children)
    if(after.length!==n||after.some((el,j)=>el!==nodes[workload==='reverse'&&next?n-j-1:j]||el.textContent!==el.dataset.id||el.className!==(workload==='toggle'&&next&&j===49?'done':'open')))throw Error('row identity, value or ordering mismatch')
    if(i>=4)samples.push({ms,...api.counters})
  }
  if(process.send)require('node:fs').writeFileSync(process.env.PAIRED_RESULT, JSON.stringify({version,workload,profile,samples}))
  ctl.stop();dom.window.close()
  console.log(JSON.stringify({version,workload,profile,samples}))
})().catch(e=>{console.error(e);process.exitCode=1})
