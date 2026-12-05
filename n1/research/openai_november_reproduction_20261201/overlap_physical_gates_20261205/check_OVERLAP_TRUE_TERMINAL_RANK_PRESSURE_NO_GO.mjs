// Exact rational complex algebra, testing compressed rank-one physical GW rows.
const cp=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]];
const sc=(a,x)=>[x*a[0],x*a[1]];
const cj=a=>[a[0],-a[1]];
const norm=a=>a[0]*a[0]+a[1]*a[1];
let count=0;
for(let k=1n;k<=7n;k++)for(let j=1n;j<k+3n;j++)for(let l=1n;l<=14n;l++){
 const x=k*k,y=j*j,d=x+y, si=2n*k*j; // D=(k²+i k j)/(k²+j²)
 const D=[x,si/2n], diff=[d-x,-si/2n];
 for(let n=1n;n<=l;n++){
  // m=n/l; D_m numerator W, denominator L=l*d
  const W=add(sc(D,l-n),[n*d,0n]),L=l*d, DD=norm(W),G=sc(cj(W),L);
  if(l*G[0]*DD<n*norm(G))throw Error("Re inverse coercivity");
  const Dprime=cp(cp(G,diff),G); // G'_m = -Dprime /(d DD²)
  for(let tau=0n;tau<=9n;tau++){
   // X=1+tau*G/ DD, rank 1 normalized row
   const X=add([DD,0n],sc(G,tau));
   const N=cp(Dprime,cj(X))[0]*tau;
   if((N<0n?-N:N)*n>l*d*DD*norm(X))throw Error("rank-one pressure bound");
   count++;
  }
 }
}
console.log(count+" exact physical GW inverse and rank-pressure identities");
