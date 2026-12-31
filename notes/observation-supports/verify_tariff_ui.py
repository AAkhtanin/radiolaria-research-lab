"""Optional local test. Python 3.11+ and Node.js 18+, no browser or network.
Usage: python3 -ISB verify_tariff_ui.py [path/to/tariff.py]
"""
from pathlib import Path
import sys,runpy,subprocess,json
here=Path(__file__).resolve().parent
reference=runpy.run_path(sys.argv[1] if len(sys.argv)>1 else str(here/'tariff.py'))
code=(here/'tariff.html').read_text(encoding='utf-8').split('<script>')[1].split('</script>')[0]
mock="""
const dom={},events={},buttons=[119,120,122].map(run=>({dataset:{run},setAttribute(k,v){this[k]=v}}));
const document={
  getElementById(id){return dom[id]??={addEventListener(k,v){this[k]=v}}},
  querySelectorAll(){return buttons},
  addEventListener(k,v){events[k]=v}
};
"""
tests="""
const assert=require('node:assert/strict');
const outcome=[];
for(const n of [119,120,122]){
  events.click({target:{dataset:{run:n}}});
  assert.equal(buttons.filter(b=>b['aria-pressed']==='true')[0].dataset.run,n);
  assert.equal((dom.allrows.innerHTML.match(/<tr>/g)||[]).length,50);
  assert.equal((dom.pairs.innerHTML.match(/<tr>/g)||[]).length,2);
  assert.equal((dom.checks.innerHTML.match(/<tr>/g)||[]).length,4);
  assert.equal(dom.source.hash,'L'+({119:1398,120:1421,122:1463})[n]);
  for(const r of data.rows){
    dom.density.input({target:{value:String(r.g)}});
    assert.equal(dom.grams.textContent,r.g);
    assert.equal(dom.boxes.textContent,r.boxes);
    assert.equal(dom.kg.textContent,r.kg+' kg');
    assert.equal(dom.price.textContent,euros(r.price));
    assert.equal(dom.fit.textContent,r.fit?'Within':'Over');
    assert.equal((dom.band.innerHTML.match(/<span/g)||[]).length,50);
    assert.equal((dom.band.innerHTML.match(/here/g)||[]).length,1);
    assert.equal(r.fit,r.boxes<=8);
    if(n!==119)assert.equal(r.fit,r.kg<=data.maxKg);
  }
  events.click({target:{dataset:{density:'143'}}});
  assert.equal(dom.grams.textContent,143);
  outcome.push([n,data]);
}
console.log(JSON.stringify(outcome));
"""
res=subprocess.run(['node','-'],input=mock+code+tests,text=True,capture_output=True)
if res.returncode: raise RuntimeError(res.stderr)
if not __debug__:raise SystemExit('Assertions required')
for n,data in json.loads(res.stdout):
    expected=[reference['quote'](n,g) for g in range(130,180)]
    actual=[(r['boxes'],r['kg'],r['price']) for r in data['rows']]
    assert actual==expected
    rows=[(b,w,p<=1530) for b,w,p in expected]
    assert data['count']==sum(fit for b,w,fit in rows)==(35 if n==122 else 48)
    for pair,(i,j) in zip(data['checks'],[(0,2),(1,2),(1,0),(0,1)],strict=True):
        assert (pair is None)==reference['determines'](rows,i,j)
        if pair:
            a,b=[rows[r['g']-130] for r in pair]
            assert a[i]==b[i] and a[j]!=b[j]
    print(n,'copies, 50 quotes, 4 determination tests and all displayed witnesses matched.')
print('PASS. DOM events simulated in Node. No rendering test.')
