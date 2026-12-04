const pow=(x,n)=>x**BigInt(n);
const chunks=(n,p,q)=>{const z=[];for(let a=0;a<n;){const b=Math.min(n,a+Math.max(1,Math.floor(p*(a+1)/q)));z.push([a,b]);a=b}return z};
let checks=0;
for(let N=4;N<=138;N++){
 const n=N>>1;
 for(let j=0;j<=16;j++){
  const v=BigInt(j),w=16n; const k=r=>pow(v,r)*pow(w,N-r)+pow(w,r)*pow(v,N-r),star=k(n);
  const R=Array.from({length:n+1},(_,r)=>k(r)-star);
  let target=0n, moment=0n;
  for(let r=0;r<n;r++)target+=R[r]+R[r+1];
  for(let i=1;i<n;i++)moment+=BigInt(i*i)*(R[i-1]-2n*R[i]+R[i+1]);
  if(moment!==target-BigInt(n*n)*R[n-1])throw Error('convexity moment');
  checks++;
  for(const [p,q] of [[1,1],[1,2],[1,3],[1,5],[2,3]]){
   let U=0n,E=0n;
   const pieces=chunks(n,p,q);
   for(const [a,b] of pieces){
    U+=BigInt(b-a)*(R[a]+R[b]);
    for(let i=a+1;i<b;i++)E+=BigInt((i-a)*(b-i))*(R[i-1]-2n*R[i]+R[i+1]);
   }
   if(U-target!==E||E<0n||BigInt(4*q*q)*E>BigInt(p*p)*target)throw Error('relative trapezoid bracket');
   checks+=3;
  }
 }
}
console.log(checks+' exact convexity checks passed across both period parities');
