// Four binary fields in kxyz order. Start with the corner construction,
// then solve each set of margins by enumerating four 2x2 blocks.
import assert from 'node:assert/strict'
const row=(k,x,y,z)=>8*k+4*x+2*y+z
const seq=n=>Array.from({length:n},(_,i)=>i)
const inc=(a,i)=>{a[i]++}
const sorted=a=>a.slice().sort((i,j)=>i-j)
const word=i=>i.toString(2).padStart(4,'0')
function reports(A){
 const m=Array(20).fill(0)
 for(const i of A){
   inc(m,i>>1);inc(m,8+((i>>2)<<1)+(i&1));inc(m,16+(i&3))
 }
 return m
}
function solve(m) {
 let list=[[]]
 for(let i=0;i<4;i++){
  const a=m[2*i],b=m[2*i+1],c=m[8+2*i],d=m[9+2*i]
  assert.equal(a+b,c+d)
  const tables=[]
  for(let x=Math.max(0,c-b);x<=Math.min(a,c);x++){
   tables.push([x,a-x,c-x,b-c+x].flatMap((n,j)=>Array(n).fill(4*i+j)))
  }
  list=list.flatMap(t=>tables.map(s=>t.concat(s)))
 }
 return list.filter(t=>String(reports(t))===String(m))
}
function connected(A){
 if(!A.length)return true
 const reached=new Set([A[0]])
 for(const x of reached)for(const y of A)
   if(!((x^y)&4)||!((x^y)&2))reached.add(y)
 return reached.size===A.length
}
function passes(A){
 const occ=[...new Set(A)], left=occ.filter(i=>i<8), right=occ.filter(i=>i>=8).map(i=>i-8)
 assert(connected(left)&&connected(right))
 return connected(left.filter(i=>right.includes(i)))
}
// Read just the three reports. No orientation, answer key, or decoded table is available.
function question(m) {
 const xy=seq(4).map(i=>m[i]+m[4+i])
 const R=xy.indexOf(3)
 assert(R>=0)
 const x=R>>1,y=R&1,k=m[R]===1?0:1
 const op=x^1
 const candidates=[0,1].filter(i=>{
   const base=4*i+2*op
   return m[base]===1&&m[base+1]===1&&m[8+base]===1&&m[9+base]===1
 })
 assert.equal(candidates.length,1)
 const fixed=8+4*(1-candidates[0])+2*op
 assert.equal(Math.min(m[fixed],m[fixed+1]),0)
 return row(k,x,y,m[fixed]?0:1)
}
// Independent check using equivalence joins on the occupied rows.
function direct(A){
 const t=[...new Set(A)], n=t.length
 const equal=mask=>t.map(a=>t.map(b=>((a^b)&mask)===0))
 function join(P,Q){
  const J=P.map((r,i)=>r.map((p,j)=>p||Q[i][j]))
  for(let k=0;k<n;k++)for(let i=0;i<n;i++)if(J[i][k])
    for(let j=0;j<n;j++)J[i][j] ||= J[k][j]
  return J
 }
 assert.deepEqual(join(equal(12),equal(10)),equal(8))
 const pairs=[]
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if((t[i]^t[j])===8)pairs.push([i,j])
 // Both fixed-point hypotheses force identical xyz. Each such class has size at most two.
 let violations=0
 for(const subset of seq(1<<pairs.length)){
  const P=equal(15)
  pairs.forEach(([i,j],s)=>{if(subset&(1<<s)) P[i][j]=P[j][i]=true})
  const fixed=L=>{
   const comp=equal(15^L)
   return join(P,equal(L)).every((line,i)=>line.every((b,j)=>(b&&comp[i][j])===P[i][j]))
  }
  if(fixed(12)&&fixed(10)&&!fixed(8)) violations++
 }
 return violations===0
}
let checked=0
const distinct=new Set()
for(const axis of ['x','y'])for(const other of [0,1]){
 // Normal form: retained 00, lost 11, first changed key 0, 00 changes from z=0 to z=1.
 const A=[],B=[]
 for(let x of [0,1])for(let y of [0,1]){
  const k=x?other:0,z=x^y
  A.push(row(k,x,y,z));B.push(row(k,x,y,z^1))
  const fixed=x+y===0?[0,1]:x+y===2?[0]:((axis==='x'?x:y)===0?[0]:[])
  for(const v of fixed){A.push(row(1-k,x,y,v));B.push(row(1-k,x,y,v))}
 }
 let demo
 for(const flip of seq(16)){
   const a=sorted(A.map(i=>i^flip)),b=sorted(B.map(i=>i^flip)),m=reports(a)
   assert.deepEqual(m,reports(b)); assert(!distinct.has(String(m)));distinct.add(String(m))
   const ts=solve(m), bad=ts.filter(t=>!passes(t)), good=ts.filter(passes)
   const ask=question(m)
   for(const t of ts){
     assert.equal(direct(t),passes(t))
     assert.equal(t.includes(ask),!passes(t))
     checked++
   }
   assert.deepEqual(bad,[a]);assert(good.some(t=>String(t)===String(b)))
   assert.equal(ts.length,axis==='x'?3:2)
   assert.equal(ts.filter(t=>new Set(t).size===8).length,2)
   const bits=seq(16).filter(i=>good.every(t=>t.includes(i)!==a.includes(i)))
   const expected=seq(16).filter(i=>{
     const base=(i^flip)>>2
     return base===0 || (axis==='y' && base===2*other+1)
   })
   assert.deepEqual(bits,expected)
   if(flip===0)demo=bits.map(word)
 }
 console.log('retained and gained share',axis,'| changed keys',other?'different':'same',
   '| 16 labelled inputs | robust queries on representative',demo.join(' '))
}
assert.equal(distinct.size,64)
console.log('64 distinct triples. Each orbit has 16 members under independent bit complements.')
assert.equal(checked,160)
console.log('A query computed from the reports alone matched the direct test on all 160 completions.')
console.log('PASS')
