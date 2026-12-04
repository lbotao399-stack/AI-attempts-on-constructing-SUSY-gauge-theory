import assert from "node:assert/strict";
let checks=0;
const eq=(a,b)=>{assert.equal(a,b);checks++}, ok=a=>{assert.ok(a);checks++};
const det=C=>C[0][0]*(C[1][1]*C[2][2]-C[1][2]*C[2][1])-C[0][1]*(C[1][0]*C[2][2]-C[1][2]*C[2][0])+C[0][2]*(C[1][0]*C[2][1]-C[1][1]*C[2][0]);
const pf=M=>{if(!M.length)return 1n;let z=0n;for(let j=1;j<M.length;j++){const ix=M.map((_,i)=>i).filter(i=>i>0&&i!==j);z+=(j%2?1n:-1n)*M[0][j]*pf(ix.map(a=>ix.map(b=>M[a][b])));}return z;};
const antisym=v=>[[0n,v[2],-v[1]],[-v[2],0n,v[0]],[v[1],-v[0],0n]];
function mat(a,b,C){const A=antisym(a),B=antisym(b);return [...A.map((r,i)=>[...r,...C[i]]),...B.map((r,i)=>[...C.map(x=>-x[i]),...r])];}
const dot3=(a,C,b)=>a.reduce((s,x,i)=>s+x*C[i].reduce((t,y,j)=>t+y*b[j],0n),0n);
let gen=3393n;function rng(){gen=gen*16807n%2147483647n;return gen%47n-23n;}
for(let t=0;t<3072;t++){const a=[rng(),rng(),rng()],b=[rng(),rng(),rng()],C=a.map(()=>[rng(),rng(),rng()]);
const z=[0n,0n,0n],d=det(C),s=dot3(a,C,b);
eq(pf(mat(a,b,C)),-d+s);eq(pf(mat(z,b,C)),-d);eq(pf(mat(a,z,C)),-d);
eq(pf(mat(a,b,C.map(row=>row.map(x=>2n*x)))),-8n*d+2n*s);
eq(pf(mat(a.map(x=>3n*x),b.map(y=>5n*y),C)),-d+15n*s);
}
const sd=(N,a,b)=>Math.min(Math.abs(a-b),N-Math.abs(a-b));
for(const N of [48,72,96])for(const g of [4,5,7])for(let s=0;s<N;s+=9)for(let t=s+Math.floor(N/4);t<N;t+=11){
 const cls=Array.from({length:Math.floor(N/g)},(_,k)=>k*g).filter(x=>sd(N,x,s)>=2&&sd(N,x,t)>=2);
 for(const q of [s,t]){
 const h=1+Math.min(...cls.map(a=>sd(N,a,q)));
 for(let k=0;k<=N;k++){const a=h-1+k*g,b=a+g;ok(cls.filter(x=>sd(N,x,q)>=a&&sd(N,x,q)<b).length<=2);}
 }
 for(const a of cls)for(const b of cls){
 const path=[sd(N,s,a),sd(N,a,b),sd(N,b,t)];
 ok(path.reduce((x,y)=>x+y,0)>=sd(N,s,t));ok(3*Math.max(...path)>=sd(N,s,t));
 }
}
for(let n=2n;n<=17n;n++){
 // N=n^10, h_s=N, h_t=n^3 (i.e. N^(3/10)); relative one-cross ratio n^-5.
 const N=n**10n,hs=N,ht=n**3n,Cdiag=N**2n;
 const C=[[Cdiag,0n,0n],[0n,Cdiag,0n],[0n,0n,Cdiag]];
 const a=[0n,0n,ht**5n],b=[0n,0n,hs**5n];
 const denom=hs**5n*ht**5n;
 // Homogenize blocks by N^5 hs^5 ht^5 for C~N^-3 and a~hs^-5, b~ht^-5.
 const M=mat(a.map(x=>x*N**5n),b.map(x=>x*N**5n),C.map(r=>r.map(x=>x*denom)));
 const free=-((Cdiag*denom)**3n),diff=pf(M)-free;
 eq(diff*denom,-free*N**6n);
 eq(diff*n**5n,-free);
}
console.log({checks});
