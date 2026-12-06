// Exact algebraic replay: native frame reduction, contact gain, positive-source scale.
let checks=0; const ck=(x)=>{if(!x)throw Error("failed "+checks);checks++};
for(let n=1;n<=4;n++)for(let span=1;span<32;span++)for(let frame=1;frame<40;frame++){
  // Columns picked from the unnormalized 4x4 Hadamard matrix; divide by 2.
  const H=[[1n,1n,1n,1n],[1n,-1n,1n,-1n],[1n,1n,-1n,-1n],[1n,-1n,-1n,1n]];
  const k=H.filter((_,i)=>(span>>i)&1).length;
  const P=H.map((_,i)=>H.map((_,j)=>H.reduce((a,c,r)=>a+((span>>r)&1?c[i]*c[j]:0n),0n)));
  const X=Array.from({length:n},(_,l)=>Array.from({length:4},(_,i)=>BigInt((i*frame%7+l*span%9+frame*l)%13-6)));
  const F=X.map(x=>x.reduce((a,v)=>a+v*v,0n));
  const TrF=F.reduce((a,v)=>a+v,0n), cap=F.reduce((a,v)=>a>v?a:v,0n);
  const C=X.map(x=>P.reduce((a,r,i)=>a+x[i]*r.reduce((b,v,j)=>b+v*x[j],0n),0n)); // 4 C_l
  ck(C.every(c=>c>=0n&&c<=4n*cap));
  ck(C.reduce((a,c)=>a+c*c,0n)<=4n*cap*C.reduce((a,c)=>a+c,0n));
  ck(C.reduce((a,c)=>a+c,0n)<=4n*TrF*BigInt(k));
  // W is spectral in this replay, so contact slots may be bounded by u independently.
  const u=BigInt(1+(span+frame)%5), weights=H.map((_,r)=>BigInt((r*span+frame)%Number(u+1n)));
  const CW=X.map(x=>H.reduce((a,v,r)=>a+(((span>>r)&1)?weights[r]*v.reduce((b,t,i)=>b+t*x[i],0n)**2n:0n),0n));
  ck(CW.every((a,i)=>a<=u*C[i]));
  ck(CW.reduce((a,c)=>a+c*c,0n)<=16n*u*u*cap*TrF*BigInt(k));
}
console.log(checks+" exact frame and contact checks");
