// Exact integer transfer-gap, polarized overlap, and rational-window checks.
let checks=0;
const ck=x=>{if(!x)throw Error('exact comparison');++checks;};
const pow=(a,n)=>a**BigInt(n);
for(let N=4;N<=40;N++)for(let j=1;2*j<=N;j++)for(let x=1n;x<=9n;x++)for(let y=0n;y<=x;y++){
 const total=pow(x,N)+pow(y,N), m=pow(x,N-j)*pow(y,j)+pow(x,j)*pow(y,N-j);
 ck(m<=total);
 for(const theta of [1n,2n,3n]){
  const r=BigInt(N)-theta, l=BigInt(N);
  const W=(x-y)**2n, V=(x+y)**2n,w=(l-r)**2n,v=(l+r)**2n;
  const C=w*V-v*W;
  if(y*l<r*x)ck(C<0n);
  else {
   ck(C>=0n&&C<=w*V);
   const q=Math.floor(N/3);
   const z=pow(x,N-q)*pow(y,q)+pow(x,q)*pow(y,N-q);
   ck(z*pow(l,q)*w*V>=pow(r,q)*m*C);
  }
 }
}
for(let a=1n;a<=8n;a++)for(let b=1n;b<=8n;b++)for(let x=-4n;x<=4n;x++)for(let y=-4n;y<=4n;y++){
 // Scale each pair by 2. D_01=a*x, D_10=b*x and similarly for y.
 const ap=(a+b)*x,bp=(b-a)*x, aq=(a+b)*y,bq=(b-a)*y;
 ck((a+b)*bp===(b-a)*ap);
 ck(bp*bq*(a+b)**2n===ap*aq*(b-a)**2n);
}
console.log(checks+' exact native partner and rational window comparisons');
