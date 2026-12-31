// Node 18+. Independent checks of the two quarter counts and the width refinement.
// Generate the three pair tables from shared one-bit sums. Enumerate neither
// subspaces nor eight-way tables for this census. All arithmetic is integral.
import assert from 'node:assert/strict'
function choose(n,k){
  if(n<k) return 0
  let v=1
  for(let i=1;i<=k;i++) v=v*(n+1-i)/i
  assert(Number.isSafeInteger(v))
  return v
}
const min = Math.min, max = Math.max
const totals = []
for(let N=1;N<=18;N++){
  const layers=Array.from({length:1+Math.floor(N/2)},()=>[0,0,0,0])
  const widthCounts=new Map()
  let all=0, positive=0, unique=0, varying=0, rectangles=0, classes=0, noLaw=0, geometricNoLaw=0
  let posUnique=0, posNo=0, posGeoNo=0, maxChoices=0
  for(let a=0;a<=N;a++)for(let b=0;b<=N;b++)for(let c=0;c<=N;c++)
  for(let p=max(0,a+b-N);p<=min(a,b);p++)
  for(let q=max(0,a+c-N);q<=min(a,c);q++)
  for(let r=max(0,b+c-N);r<=min(b,c);r++){
    all++
    const A=N-a-b+p, B=N-a-c+q, C=N-b-c+r
    const U=min(p,q,r), V=min(A,B,C)
    const S=N-a-b-c+p+q+r
    const pos=min(A,B,C,U,a-p,b-p,a-q,c-q,b-r,c-r)>0
    if(pos) positive++
    // Parameter h = mass at 111. Direct bounds from the eight ordinary cells.
    const lo=max(0,p+q-a,p+r-b,q+r-c), hi=min(S,p,q,r)
    const width=hi-lo
    const geom=(lo<=U)
    assert.equal(lo,max(0,S-V))
    assert.equal(geom,S<=U+V)
    const opposite=[S,A+p-S,B+q-S,C+r-S]
    assert.equal(opposite.reduce((u,v)=>u+v),N)
    if(width<0){
      noLaw++
      assert.equal(geom,S<0)
      if(geom) geometricNoLaw++
      if(pos){posNo++;if(geom)posGeoNo++}
    } else {
      assert(geom)
      if(!width){unique++; if(hi<U) varying++}
      for(let j=1;j<=U-hi;j++){
        const tag=width*32+j
        widthCounts.set(tag,1+(widthCounts.get(tag)??0))
      }
    }
    if(!pos || width>0)continue
    const exceptional=opposite.filter(v=>v<=0)
    assert.deepEqual(exceptional,[width])
    const id=opposite.indexOf(width)
    layers[-width][id]++
    if(width===0){
      posUnique++
      assert.equal(U>hi,id===0)
      if(!id){
        const choices=(U+1)*(V+1)
        classes+=choices
        maxChoices=max(maxChoices,choices)
        rectangles++
      }else assert.equal(S,U+V)
    }
    if(id===0){
      // Removing j forced planes leaves six positive axes of mass N-2j.
      const j=-S
      assert.equal(A+B+C+p+q+r,N-2*j)
      assert.deepEqual([C+p+q+j,B+p+r+j,A+q+r+j],[a,b,c])
      assert.equal(N-2*j-(a-j)-(b-j)-(c-j)+p+q+r,0)
    }
  }
  for(let j=0;j<layers.length;j++)
    assert.deepEqual(layers[j],Array(4).fill(choose(N-2*j-1,5)))
  for(let w=0;4*w<=N;w++)for(let j=1;j<=N;j++){
    const v=N-4*w-3*j
    assert.equal(widthCounts.get(w*32+j)??0,choose(v+6,6)-choose(v+2,6))
  }
  assert.equal(unique,choose(N+7,7)-2*choose(N+3,7)+choose(N-1,7))
  assert.equal(varying,choose(N+3,6)-choose(N-1,6))
  assert.equal(posUnique,4*rectangles)
  assert.equal(posNo,4*posGeoNo)
  assert.equal(noLaw,4*geometricNoLaw)
  if(N===12){
    assert.deepEqual([all,positive,unique,varying,posUnique,rectangles,posNo,posGeoNo,classes,maxChoices],
      [63553,8545,37848,4543,1848,462,592,148,2077,9])
    console.log('N=12, strictly positive, rows j=0,1,2,3 in orientation order 000/111,001/110,010/101,011/100')
    console.log(JSON.stringify(layers.slice(0,4)))
    console.log('Configurations up to isomorphism in the 462 rectangles:',classes,'maximum per report:',maxChoices)
  }
  totals.push([N,all,positive,unique,varying,posUnique,rectangles,posNo,posGeoNo])
}
console.log('N consistent positive unique_all variable_all unique_positive rectangles no_law_positive geometric_no_law_positive')
for(const rec of totals)console.log(rec.join(' '))

// Actual vector configurations. Rank is computed over the two-element field.
// Coordinates a,b,c,p,q,r have masks 1,2,4,8,16,32.
function span(gens){
  const W=new Set([0])
  for(const v of gens)for(const x of [...W])W.add(x^v)
  return W
}
const cap=(A,B)=>new Set([...A].filter(v=>B.has(v)))
const dim=W=>Math.log2(W.size)
const A=span([1,8,16]), B=span([2,8,32])
console.log('F2 N=6, h g defect')
for(const h of [0,1])for(const g of [0,1]){
  const C=span([g?3:4,...(h?[8,48]:[16,32])])
  for(const [X,Y] of [[A,B],[A,C],[B,C]]){
    const p=dim(cap(X,Y))
    assert.deepEqual([6-dim(X)-dim(Y)+p,dim(Y)-p,dim(X)-p,p],[1,2,2,1])
  }
  const t=dim(cap(cap(A,B),C)), codim=6-dim(span([...A,...B,...C]))
  const defect=dim(cap(span([...A,...B]),C))-dim(span([...cap(A,C),...cap(B,C)]))
  assert.deepEqual([t,codim,defect],[h,g,h+g])
  console.log(t,codim,defect)
}
console.log('PASS')
