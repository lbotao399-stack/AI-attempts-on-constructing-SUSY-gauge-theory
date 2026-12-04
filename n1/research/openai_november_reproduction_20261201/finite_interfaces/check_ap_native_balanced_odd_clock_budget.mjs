// Integer replay: both AP arcs, partner Poisson and exact rational interval Green sums.
const pow=(a,n)=>a**BigInt(n);
const ck=x=>{if(!x)throw Error('identity');++c;};
let c=0;
for(let N=6;N<=29;N++)for(let j0=1;2*j0+2<=N;j0++)for(let a=1n;a<=8n;a++)for(let b=0n;b<=a;b++){
 const m=N-2*j0, boost=(a+b)**2n, w=(a-b)**2n;
 const K=k=>pow(a,N-k)*pow(b,k)+pow(a,k)*pow(b,N-k);
 const A=k=>boost*K(k),B=k=>w*K(k);
 const G=(t,k)=>BigInt(Math.min(t,k)*(m-Math.max(t,k)));
 for(let t=1;t<m;t++){
  ck(A(j0+t-1)-2n*A(j0+t)+A(j0+t+1)===B(j0+t-1)+2n*B(j0+t)+B(j0+t+1));
  let s=0n,ws=0n;
  for(let k=0;k<=m;k++){
   const W=k===0?G(t,1):k===m?G(t,m-1):4n*G(t,k)-(k===t?BigInt(m):0n);
   ck(W>=0n); ws+=W;s+=W*B(j0+k);
   const f=Math.min(k,m-k);
   ck(B(j0+k)===B(j0+f));
   const lo=2*Math.floor(f/2),hi=Math.min(Math.floor(m/2),lo+1);
   ck(B(j0+hi)<=B(j0+f)&&B(j0+f)<=B(j0+lo));
  }
  ck(ws===2n*BigInt(t*(m-t)*m));
  ck(s===BigInt(m)*(A(j0)-A(j0+t)));
 }
}
console.log(c+' exact AP clock, Green weight, and coarse bracket assertions');
