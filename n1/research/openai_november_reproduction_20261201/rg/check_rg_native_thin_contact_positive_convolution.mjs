import assert from 'node:assert/strict';
let checks=0;const ok=x=>{assert(x);checks++;};
const choose=(n,k)=>{let x=1n;for(let j=1;j<=k;j++)x=x*BigInt(n+1-j)/BigInt(j);return x;};
const dot=(x,y)=>x.reduce((a,v,i)=>a+v*y[i],0n), tr=(x,k)=>x.map((_,i)=>x[(i-k%x.length+x.length)%x.length]);
const sum=(xs)=>xs.reduce((a,b)=>a+b,0n);
function shiftDiff(f,r,L){return f.map((_,i)=>sum(Array.from({length:r+1},(_,j)=>(-1n)**BigInt(j)*choose(r,j)*tr(f,j*L)[i])));}
function weights(r,L){let a=[1n];for(let t=0;t<r;t++){const b=Array(a.length+L-1).fill(0n);a.forEach((v,i)=>{for(let j=0;j<L;j++)b[i+j]+=v;});a=b;}return a;}
for(let N=5;N<=15;N++)for(let r=1;r<=4;r++)for(let L=1;L<=5;L++){
 const w=weights(r,L),d=sum(w),j=Array.from({length:N},(_,i)=>BigInt(i*i-2*i+3)), k=Array.from({length:N},(_,i)=>BigInt((i*i*i+2)%7));
 const a=shiftDiff(j,r,1), b=shiftDiff(k,r,1), c=shiftDiff(j,r,L), e=shiftDiff(k,r,L);
 for(let i=0;i<N;i++){ok(c[i]===sum(w.map((v,j)=>v*tr(a,j)[i])));ok(e[i]===sum(w.map((v,j)=>v*tr(b,j)[i])));}
 const H=(x,y)=>sum(x.map((v,i)=>v*y[i]*BigInt(2+i))); // nonstationary fixed-history positive metric
 const dAB=d*sum(w.map((v,n)=>v*H(tr(a,n),tr(b,n))))-H(c,e);
 const cov=sum(w.map((v,n)=>sum(w.map((u,m)=>u*v*H(tr(a,n).map((x,i)=>x-tr(a,m)[i]),tr(b,n).map((x,i)=>x-tr(b,m)[i]))))));
 ok(2n*dAB===cov);
 // Stationary metric and exact two-sided derivative bound.
 const defect=d*d*dot(a,a)-dot(c,c);
 const grad=shiftDiff(a,1,1);
 ok(defect>=0n);ok(12n*defect<=BigInt(r*(L*L-1))*d*d*dot(grad,grad));
 const v2=sum(w.map((v,n)=>sum(w.map((u,m)=>u*v*BigInt((n-m)**2)))));
 ok(6n*v2===BigInt(r*(L*L-1))*d*d);
}
console.log(checks+' exact stencil and Gram assertions');
