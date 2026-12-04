// Exact native AP gap-kernel inequalities, including zero/infinite gaps.
import assert from 'node:assert/strict';
const p=(x,n)=>x**BigInt(n);
const add=(a,b)=>[a[0]*b[1]+b[0]*a[1],a[1]*b[1]];
const mul=(a,b)=>[a[0]*b[0],a[1]*b[1]];
const neg=(a)=>[-a[0],a[1]], sub=(a,b)=>add(a,neg(b));
const div=(a,b)=>[a[0]*b[1],a[1]*b[0]];
const le=(a,b)=>a[0]*b[1]<=b[0]*a[1];
const K=(n,j,[a,b])=>[p(a,j)*p(b,n-j)+p(a,n-j)*p(b,j),p(b,n)+p(a,n)];
const one=[1n,1n], powers=(r,j)=>[p(r[0],j),p(r[1],j)];
let count=0;
for(let n=6;n<=30;n++)for(let j=1;j<Math.floor(n/2);j++)for(let h=1;j+h<=Math.floor(n/2);h++){
 const ell=Math.floor(n/3);
 for(const G of [[1n,4n],[2n,3n],[7n,8n]]){
  const rho=div(K(n,j+h,G),K(n,j,G));
  assert(le(powers(G,h),rho)&&le(rho,one));count++;
  for(let z=0n;z<=12n;z++){
   const atom=[z,12n];
   const left=sub(K(n,j+h,atom),mul(rho,K(n,j,atom)));
   const right=mul(div(sub(one,rho),powers(G,ell)),K(n,ell,atom));
   assert(le(left,right));count++;
   if(le(atom,G)){assert(le(left,[0n,1n]));count++;}
   else {assert(le([0n,1n],left));count++;}
   if(z===12n) {assert(le(left,sub(one,rho))&&le(sub(one,rho),left));count++;}
  }
 }
}
console.log(count+' exact native AP upper-cone and clock-factor comparisons');
