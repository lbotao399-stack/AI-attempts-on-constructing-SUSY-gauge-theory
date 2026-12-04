import assert from "node:assert/strict";
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a}
function Q(a,b=1n){if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]}
const add=([a,b],[c,d])=>Q(a*d+b*c,b*d),mul=([a,b],[c,d])=>Q(a*c,b*d);
function binom(n,k){let a=1n;for(let j=1n;j<=k;j++)a=a*(n-j+1n)/j;return a}
let n=0;
for(let k=1n;k<=10n;k++)for(let L=2n;L<=30n;L++){
 const x=Array.from({length:Number(k)},(_,j)=>4n*L*L*BigInt(j+1)**2n);
 const a=x.map(t=>x.reduce((v,y)=>y===t?v:mul(v,Q(1n-y,t-y)),Q(1n)));
 for(let d=0n;d<k;d++){assert.deepEqual(x.reduce((v,t,j)=>add(v,mul(Q(t**d),a[j])),Q(0n)),Q(1n));n++;}
 for(let r=1n;r<=6n;r++){
  const z=new Map();
  for(const [i,b] of a.entries()){
   const J=BigInt(i+1);
   for(let j=0n;j<=r;j++){const x=L*J*(r-2n*j);z.set(x,add(z.get(x)??Q(0n),mul(b,Q((-1n)**j*binom(r,j),(2n*L*J)**r))));}
  }
  for(let d=0n;d<=r+2n*(k-1n);d++){
   const exact=Array.from(z).reduce((v,[x,a])=>add(v,mul(a,Q(x**d))),Q(0n));
   let baseline=Q(0n);
   for(let j=0n;j<=r;j++)baseline=add(baseline,Q((-1n)**j*binom(r,j)*(r-2n*j)**d,2n**d));
   assert.deepEqual(exact,baseline);n++;
  }
 }
}
console.log(n+" exact checks");
