// Exact algebraic replay of the local first-moment hard pin.
const p=1009,M=4,mod=x=>((x%p)+p)%p;
const pw=(a,n)=>n===0?1:mod(pw(mod(a*a),n>>1)*(n&1?a:1));
const inv=a=>{if(!mod(a))throw Error("zero divisor");return pw(mod(a),p-2);};
const ii=Array.from({length:p},(_,i)=>i).find(i=>mod(i*i)===p-1);
const a=f=>Array.from({length:M},(_,i)=>Array.from({length:M},(_,j)=>mod(f(i,j))));
const I=a((i,j)=>i===j?1:0);
const add=(x,y)=>a((i,j)=>x[i][j]+y[i][j]), sub=(x,y)=>a((i,j)=>x[i][j]-y[i][j]);
const mul=(x,y)=>a((i,j)=>x[i].reduce((s,v,k)=>s+v*y[k][j],0)),T=x=>a((i,j)=>x[j][i]);
const mi=x=>{
 let z=x.map((r,i)=>[...r,...I[i]]);
 for(let i=0;i<M;i++){const h=z.findIndex((r,j)=>j>=i&&r[i]);if(h<0)return;
 [z[h],z[i]]=[z[i],z[h]];const b=inv(z[i][i]);z[i]=z[i].map(v=>mod(v*b));
 for(let k=0;k<M;k++)if(k!==i){const v=z[k][i];z[k]=z[k].map((w,j)=>mod(w-v*z[i][j]));}}
 return z.map(r=>r.slice(M));
};
let n=0;
const eq=(x,y)=>x.forEach((r,i)=>r.forEach((v,j)=>{if(v!==y[i][j])throw Error("pinned resolvent");n++;}));
for(let f=1;f<=101;f++){
 const H=a((i,j)=>f*i*j+3*f*(i+j+1)+11*(i===j?i+f:0));
 const J=a((i,j)=>i===j?(f+9*i):0);
 const K=a((i,j)=>i<2&&j<2?(f+3*(i+j+1)+7*i*j):0);
 const Hp=add(H,mul(mul(J,K),J));
 for(let u=1;u<=3;u++){
  const lam=f+u;
  const R=mi(sub(H,a((i,j)=>i===j?ii*lam:0))),Rbar=mi(add(H,a((i,j)=>i===j?ii*lam:0)));
  const Rp=mi(sub(Hp,a((i,j)=>i===j?ii*lam:0))),Rbp=mi(add(Hp,a((i,j)=>i===j?ii*lam:0)));
  if(!R||!Rbar||!Rp||!Rbp)continue;
  const U=mi(add(I,mul(mul(mul(K,J),R),J))),Ub=mi(add(I,mul(mul(mul(K,J),Rbar),J)));
  if(!U||!Ub)throw Error("woodbury");
  const L=mul(mul(mul(J,Rbar),R),J);
  eq(L,mul(mul(J,mi(add(mul(H,H),a((i,j)=>i===j?lam*lam:0)))),J));
  eq(mul(Rp,J),mul(mul(R,J),U));
  eq(mul(mul(mul(J,Rbp),Rp),J),mul(mul(T(Ub),L),U));
 }
}
for(let k=1n;k<=15n;k++)for(let u=1n;u<=41n;u++)for(let v=1n;v<=8n;v++){
 const q=(u+v)**k,z=v**k;
 if((q-z)**2n*(u*k+v)>2n*q*q*u*k)throw Error("positive PV scalar bound");
 n++;
}
console.log(`${n} exact local first-moment and confluent scalar checks passed.`);
