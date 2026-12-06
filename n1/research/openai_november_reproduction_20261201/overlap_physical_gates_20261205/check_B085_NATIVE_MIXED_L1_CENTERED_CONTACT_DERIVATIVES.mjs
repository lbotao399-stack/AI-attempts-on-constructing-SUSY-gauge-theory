// Exact mixed centered derivative identities at points of product-reference charts.
// Table entries are differential jets with one derivative per distinct coordinate.
const n=6,N=1<<n,B=(m,i)=>(m>>i)&1,sz=m=>{let c=0;while(m){m&=m-1;c++}return c;};
let ct=0;const ck=x=>{if(!x)throw Error("check "+ct);ct++;};
for(let s=0;s<192;s++){
 const p0=Array.from({length:n},(_,i)=>1n+BigInt((i*i+3*i*s+s)%11)), p1=p0.map((v,i)=>BigInt((i*s+i*i-s*s)%9));
 const w=Array.from({length:N},(_,i)=>BigInt((s*s*13+i*i*i+97*s*i)%71-35));
 w[0]=s%2?0n:w[0]; // respect signed nodes
 const p=Array.from({length:N},(_,m)=>p0.reduce((z,v,i)=>z*(B(m,i)?p1[i]:v),1n));
 const f=w.map((_,m)=>{let v=0n;for(let a=m;;a=(a-1)&m){v+=w[a]*p[m^a];if(!a)break;}return v;});
 for(let m=0;m<N;m++){
  const d=p0.reduce((z,v,i)=>B(m,i)?z*v:z,1n);
  let centered=0n;
  for(let a=m;;a=(a-1)&m){
    const z=p0.reduce((u,v,i)=>!B(m,i)?u:B(a,i)?u*v:u*(-p1[i]),1n);
    centered+=f[a]*z;if(!a)break;
  }
  ck(centered===p[0]*w[m]*d);
 }
}
console.log(ct+" exact mixed signed derivative checks, including original-density nodes");
