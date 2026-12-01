"use strict";
const assert=require("node:assert/strict");
const ps=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const rot=[];
for(const p of ps){
 let inv=0;for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)inv+=p[i]>p[j];
 for(let m=0;m<8;m++){
   let s=[0,1,2].map(i=>(m>>i)&1?-1n:1n);
   if(s.reduce((a,b)=>a*b,1n)!==BigInt(inv%2?-1:1))continue;
   rot.push(Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>p[i]===j?s[i]:0n)));
 }
}
assert.equal(rot.length,24);let c0=0;
for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)for(let d=0;d<3;d++){
 let n=rot.reduce((s,R)=>s+R[a][c]*R[b][d],0n);
 assert.equal(n,a===b&&c===d?8n:0n);c0++;
}
let seed=1921;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
const val=()=>BigInt(rnd(11)-5), mat=(n,k)=>Array.from({length:n},()=>Array.from({length:k},val));
const sum=a=>a.reduce((x,y)=>x+y,0n);
const dot=(a,b)=>sum(a.map((x,i)=>x*b[i]));
let c1=0;
for(let z=0;z<100;z++){
 const states=Array.from({length:3},()=>({w:BigInt(1+rnd(5)),K:val(),T:mat(3,3),A:mat(3,2),B:mat(3,2)}));
 const W=sum(states.map(x=>x.w)),D=24n*W;
 for(let a=0;a<3;a++)for(let b=0;b<3;b++){
  let SK=0n,ST=0n,STK=0n,SA0=0n,SA1=0n,SB0=0n,SB1=0n,SD=0n;
  for(const x of states)for(const R of rot){
   let T=dot(R[b],x.T[0].map((_,j)=>sum(R[a].map((r,i)=>r*x.T[i][j]))));
   let A=[0,1].map(j=>dot(R[a],x.A.map(r=>r[j]))), B=[0,1].map(j=>dot(R[b],x.B.map(r=>r[j])));
   ST+=x.w*T; SK+=x.w*x.K; STK+=x.w*T*x.K;
   SA0+=x.w*A[0];SA1+=x.w*A[1];SB0+=x.w*B[0];SB1+=x.w*B[1];
   SD+=x.w*(A[0]*B[1]-A[1]*B[0]);
  }
  assert.equal(SA0,0n);assert.equal(SA1,0n);assert.equal(SB0,0n);assert.equal(SB1,0n);
  let Q=D*(STK-SD)-ST*SK;
  let trace=x=>sum(x.T.map((r,i)=>r[i]));
  let mixed=x=>sum(x.A.map((r,i)=>r[0]*x.B[i][1]-r[1]*x.B[i][0]));
  let rhs=W*sum(states.map(x=>x.w*(trace(x)*x.K-mixed(x))))-sum(states.map(x=>x.w*trace(x)))*sum(states.map(x=>x.w*x.K));
  assert.equal(3n*W*W*Q,a===b?D*D*rhs:0n);c1++;
 }
}
// Gaussian integer quaternionic determinant.
const cmul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], conj=([a,b])=>[a,-b];
const csub=([a,b],[c,d])=>[a-c,b-d], cneg=([a,b])=>[-a,-b];
let c2=0;
for(let z=0;z<1000;z++){
 let f=[val(),val()],d=[val(),val()];
 let det=csub(cmul(f,conj(f)),cmul(d,cneg(conj(d))));
 let n=sum([...f,...d].map(x=>x*x));
 assert.deepEqual(det,[n,0n]);c2++;
}
// Actual elementary ratio-three periodic geometry; every selected
// representative root has the advertised nonembedded row/neighbor census.
let c3=0;
for(const N of [12,24,36]){
 for(let i=0;i<N;i+=3)for(let j=0;j<N;j+=3){
  const o=[i,j,0,0], shift=(x,k,d)=>x.map((v,a)=>a===k?(v+d+N)%N:v);
  let isroot=x=>x.every(v=>v%3===0);
  let nbr=x=>[0,1,2,3].flatMap(k=>[-1,1].map(d=>shift(x,k,d))).filter(isroot);
  const diag=shift(shift(o,0,1),1,1);
  assert.equal(isroot(diag),false);assert.equal(nbr(diag).length,0);
  for(let d of [-1,1]){const x=shift(o,0,d);assert.equal(isroot(x),false);assert.deepEqual(nbr(x),[o])}
  c3++;
 }
}
console.log("PASS exact rotation second moments, mixed normalized quartic, quaternionic minors and cell geometry:",c0,c1,c2,c3);
