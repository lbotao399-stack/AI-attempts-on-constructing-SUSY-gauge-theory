// Exact Node replay: first-cell/AP counting, positive fiber ratio and signed Dirichlet algebra.
let n=0;const ok=p=>{if(!p)throw Error("assertion "+n);n++};
const rng=k=>Array.from({length:k},(_,i)=>i), sign=k=>Math.abs(k%2)?-1:1;
for(const N of [6,12,18,24,48]){
 const Vc=(N/3)**4,V=N**4;
 ok(V===81*Vc&&4*V-80*Vc-4*Vc===240*Vc&&3*(240*Vc)/2===360*Vc);
 for(let j=-2*N;j<=2*N;j+=3)for(let t=0;t<N;t++){
  const u=((t+j)%N+N)%N, s=sign(Math.floor((t+j)/N));
  const C=Math.floor(t/3),Nc=N/3, sc=sign(Math.floor((C+j/3)/Nc));
  ok(s===sc&&Math.floor(u/3)===((C+j/3)%Nc+Nc)%Nc);
  const t1=(t+1)%N;
  ok(s*sign(Math.floor((u+1)/N))===sign(Math.floor((t+1)/N))*sign(Math.floor((t1+j)/N)));
 }
}
for(let seed=1;seed<=96;seed++){
 const states=rng(5).map(i=>{const k=BigInt(i+1),u=BigInt(seed);
  return {E:BigInt((i*3+seed)%9), Pf:(3n+k*u)*(4n+k*u)-k*k, collar:1n+k,f:BigInt(i-2),h:BigInt((3*i+seed)%7-3)}});
 for(const {Pf} of states)ok(Pf>0n);
 const Z=(t)=>states.reduce((s,v)=>s+v.Pf*v.collar*t**v.E,0n);
 const R=2n+BigInt(seed%5),w=v=>v.Pf*v.collar*R**(2n*v.E);
 ok(states.reduce((s,v)=>s+w(v)/(R**v.E),0n)===Z(R));
 ok(states.reduce((s,v)=>s+w(v),0n)===Z(R*R));
 const sum=f=>states.reduce((s,v)=>s+w(v)*f(v),0n);
 const cov=sum(v=>v.f*v.h)*sum(()=>1n)-sum(v=>v.f)*sum(v=>v.h);
 const jump=states.reduce((s,u)=>s+states.reduce((t,v)=>t+w(u)*w(v)*(u.f-v.f)*(u.h-v.h),0n),0n);
 ok(jump===2n*cov);
}
for(let r=2n;r<=100n;r++){
 const den=r+1n,corr=r-1n;
 for(const x of [-1n,1n])for(const y of [-1n,1n]){
   const Lnum=corr*y+corr*x-den*(x+y);
   ok(Lnum===-2n*(x+y)); // exact generator eigenvalue 2/(r+1)
 }
 ok(8n*r<8n*den&&0n<corr);
}
console.log(n + ' exact assertions passed');
