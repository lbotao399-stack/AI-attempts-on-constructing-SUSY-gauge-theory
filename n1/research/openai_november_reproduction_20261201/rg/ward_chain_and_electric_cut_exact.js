"use strict";
const ok=require("node:assert/strict");
let checks=0;
const x=[[-2n,3n],[1n,-1n],[4n,1n]], sizes=[3,4,5];
const dot=(u,v)=>u.reduce((s,z,i)=>s+z*v[i],0n);
for(let j=1n;j<=9n;j++){
 const A=u=>[j*u[0]-2n*u[1],-2n*u[0]+(j-4n)*u[1]], h=(u,v)=>dot(u,A(v));
 const U=[3n,3n], Xi=x.map(v=>v.map((z,i)=>3n*z-U[i]));
 const t=h(U,U), va=Xi.reduce((s,v)=>s+h(v,U)**2n,0n), vd=Xi.reduce((s,v)=>s+Xi.reduce((s2,w)=>s2+h(v,w)**2n,0n),0n);
 for(const n of sizes){
  const p=BigInt(n*(n-1));let F=0n,V=0n; const all=3n**BigInt(n);
  function go(a){if(a.length<n){for(const v of x)go([...a,v]);return;}
   let sum=0n;for(let i=0;i<n;i++)for(let l=0;l<n;l++)if(i!==l)sum+=h(a[i],a[l]);
   F+=9n*sum;V+=(9n*sum-p*t)**2n;
  }
  go([]);ok(F===all*p*t);checks++;
  ok(V*9n===all*(12n*va*p*p/BigInt(n)+2n*vd*p));checks++;
 }
}
const K=96,fac=[1n];for(let j=1;j<=K;j++)fac[j]=fac[j-1]*BigInt(j);
const vs=[[1n,...Array(K).fill(0n)]];
for(let j=0;j<K;j++){const v=vs[j];vs.push(v.map((x,n)=>2n*x+(v[n-1]??0n)+(v[n+1]??0n)));}
const coeff=(b,n)=>vs.reduce((s,v,r)=>s+v[n]*b**BigInt(r)*200000n**BigInt(K-r)*(fac[K]/fac[r]),0n);
const base=coeff(1433407n,0);
for(let n=1;n<=K;n++){ok(1000n*coeff(1433408n,n)<898n*BigInt(n+1)*base);checks++;}
ok(449n**343n*10n**16n<500n**343n);checks++;
let choose=1n,pow=1n,total=1n;for(let i=1n;i<=342n;i++){choose=choose*(139969n-i)/i;pow*=308944n;total+=choose*pow;}
ok(total<10n**2921n);checks++;
console.log(checks+" exact independent-chain and character checks");
