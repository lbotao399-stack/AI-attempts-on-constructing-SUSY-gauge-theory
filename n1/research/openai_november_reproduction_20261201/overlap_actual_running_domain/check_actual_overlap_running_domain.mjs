// Exact declared algebra checks for the actual compact overlap running-domain proof.
// Usage: node check_actual_overlap_running_domain.mjs
import assert from 'node:assert/strict';
let checks=0;
function eq(a,b,label){assert.deepEqual(a,b,label); ++checks;}
// Gamma matrices with signed complex Gaussian-integer monomial entries.
// Tuple row representation: [column, power of i].
const I=[[0,0],[1,0]], x=[[1,0],[0,0]], y=[[1,3],[0,1]], z=[[0,0],[1,2]];
const kron=(a,b)=>a.flatMap(([i,e])=>b.map(([j,f])=>[2*i+j,(e+f)%4]));
const gamma=[kron(x,x),kron(x,y),kron(x,z),kron(y,I)];
const id=[[0,0],[1,0],[2,0],[3,0]];
const times=(a,b)=>a.map(([i,e])=>[b[i][0],(e+b[i][1])%4]);
const neg=a=>a.map(([i,e])=>[i,(e+2)%4]);
const prod=(...a)=>a.reduce(times,id);
const tr=a=>a.reduce(([r,s],[i,e],j)=>i===j?[r+[1,0,-1,0][e],s+[0,1,0,-1][e]]:[r,s],[0,0]);
for(let i=0;i<4;i++)for(let j=0;j<4;j++)eq(prod(gamma[i],gamma[j]),i===j?id:neg(prod(gamma[j],gamma[i])),'Euclidean Clifford');
const E=[0,1,2].map(i=>prod(gamma[3],gamma[i]));
const B=[[0,1],[0,2],[1,2]].map(([i,j])=>prod(gamma[i],gamma[j]));
for(const a of E)eq(tr(prod(gamma[3],a,gamma[3],a)),[4,0],'electric traced sign before common minus');
for(const a of B)eq(tr(prod(gamma[3],a,gamma[3],a)),[-4,0],'magnetic traced sign before common minus');
const e=E.map(a=>-tr(prod(gamma[3],a,gamma[3],a))[0]);
const b=B.map(a=>-tr(prod(gamma[3],a,gamma[3],a))[0]);
eq(e.concat(b).reduce((x,y)=>x+y,0),0,'isotropic compact zero-mode commutator cancels');
eq(e.reduce((x,y)=>x-2*y,0)+b.reduce((x,y)=>x+y,0),36,'full compact zero spatial c2');
for(let N=6;N<=180;N+=6){
  const a=[0,...Array(N-1).fill(1)], delta=[1,...Array(N-1).fill(0)];
  const ap=(f,r)=>r<0?-f[N+r]:r>=N?-f[r-N]:f[r];
  for(let r=0;r<N;r++)eq(ap(a,r)-ap(a,r-1),ap(delta,r)+ap(delta,r-1),'AP first difference');
  for(let r=1;r<N;r++)eq(ap(a,-r),-ap(a,r),'AP oddness');
  const h=[2,1,...Array(N-3).fill(0),1]; // fourfold cos^2(p/2)
  for(const r of [N/3-1,N/3,N/3+1]){if(r>1&&r<N-1)eq(h[r],0,'separated clover contact');}
  if(N>=12)eq(a[N/3+1]-a[N/3-1],0,'exact zero-mode Ward slope');
}
const P=(a,b=1n)=>[BigInt(a),BigInt(b)];
const add=([a,b],[c,d])=>[a*d+b*c,b*d], mul=([a,b],[c,d])=>[a*c,b*d];
const negQ=([a,b])=>[-a,b], sub=(a,b)=>add(a,negQ(b)), div=([a,b],[c,d])=>[a*d,b*c];
const sq=a=>mul(a,a);
const equals=([a,b],[c,d])=>a*d===b*c;
for(let l=2;l<=8;l++)for(let w=1;w<=5;w++)for(let e=1;e<=10;e++){
  const L=P(l),W=P(w),E0=P(e),u=div(sub(add(sq(L),sq(W)),sq(E0)),mul(P(2),W));
  const den1=sub(add(E0,W),u), den2=sub(L,u);
  const plus=add(add(E0,L),W),minus=sub(add(E0,L),W);
  if([den1,den2,plus,minus].some(([a])=>a===0n))continue;
  const rationalized=add(div(sub(P(1),div(W,L)),den2),div(mul(P(2),sq(W)),mul(L,mul(plus,minus))));
  eq(equals(div(P(1),den1),rationalized),true,'exact physical pole and doubler cancellation');
}
console.log('Exact algebra assertions:',checks);
