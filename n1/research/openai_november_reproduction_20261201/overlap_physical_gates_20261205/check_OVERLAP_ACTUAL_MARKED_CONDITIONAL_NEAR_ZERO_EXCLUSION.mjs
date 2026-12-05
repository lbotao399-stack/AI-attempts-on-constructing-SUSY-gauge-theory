// Check ordered skew-block coefficient/soft-lift capacity with exact integer amplitudes.
// This reproduces the spectral algebra, not the actual physical gauge law.
let N=0; const ck=x=>{if(!x)throw Error("check "+N);N++};
const prod=x=>x.reduce((a,b)=>a*b,1n);
for(let seed=1n;seed<=128n;seed++)for(let j=0n;j<5n;j++){
 const d=8, rho=7n, lambda=j;
 const values=Array.from({length:d},(_,k)=>(seed*13n+BigInt(k)*17n+seed*BigInt(k)*7n)%21n);
 const lift=values.map(x=>x<=rho?x+rho:x);
 const k=values.filter(x=>x<=lambda).length;
 for(let mask=0;mask<256;mask++){
 const sat=values.filter((_,i)=>((mask>>i)&1)!==0).length;
 const raw=prod(values.filter((_,i)=>((mask>>i)&1)===0)), base=prod(lift), a=Math.max(0,k-sat);
 ck(raw*rho**BigInt(sat+a)<=base*lambda**BigInt(a));
 if(!lambda&&k>sat)ck(raw===0n);
 }
}
if(typeof console!=="undefined")console.log(N+" exact identities"); N
