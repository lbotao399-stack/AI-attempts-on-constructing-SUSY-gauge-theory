import assert from 'node:assert/strict';
let checks=0;
const dist=(x,y,N)=>x.reduce((s,v,i)=>{let z=Math.abs(v-y[i]);return s+Math.min(z,N-z)},0);
for(const M of [2,3,4,5,6,7,8])for(const R of [2,3,4,7]){
 const N=M*R,o=[0,0,0,0],pts=[];let used=0;
 for(let a=0;a<M;a++)for(let b=0;b<M;b++)for(let c=0;c<M;c++)for(let d=0;d<M;d++)pts.push([a,b,c,d].map(t=>t*R));
 for(let k=0;2**k*R<=2*N;k++){
  let row=pts.filter(x=>{const t=dist(o,x,N);return 2**k*R<=t&&t<2**(k+1)*R});
  assert.ok(row.length<=(1+2**(k+2))**4);
  for(const x of row){let t=dist(o,x,N);assert.ok(2**k*R<=t&&t<2**(k+1)*R);checks++;}
  used+=row.length;checks++;
 }
 assert.equal(used,M**4-1);checks++;
}
const ip=(x,y)=>x.reduce((s,v,i)=>s+v*y[i],0n);
for(let J=2;J<12;J++){
 const d=BigInt(8*J),A=Array.from({length:J},(_,i)=>Array.from({length:J},(_,j)=>i===j?0n:BigInt((i+3*j)%5-2)));
 const L=x=>A.map(r=>ip(r,x));
 const r=A.map(a=>a.reduce((s,v)=>s+(v<0n?-v:v),0n));
 const c=r.map((_,j)=>A.reduce((s,a)=>s+(a[j]<0n?-a[j]:a[j]),0n));
 assert.ok(r.every(x=>2n*x<d)&&c.every(x=>2n*x<d));checks++;
 const max=a=>a.reduce((u,v)=>u>v?u:v,0n),norm=x=>ip(x,x);
 for(let j=0;j<J;j++){
  const v=r.map((_,k)=>BigInt((j+2*k)%7-3));const w=L(v);
  assert.ok(norm(w)<=max(r)*max(c)*norm(v));checks++;
 }
}
console.log(checks+' exact packing and block-Schur checks');
