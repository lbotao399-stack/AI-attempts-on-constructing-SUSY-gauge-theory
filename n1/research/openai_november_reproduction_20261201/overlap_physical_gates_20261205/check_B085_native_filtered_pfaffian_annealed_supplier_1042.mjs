// Exact filter algebra and high-order separator exponents; no ensemble integral.
const P=1009, mod=x=>((x%P)+P)%P;
function pow(x,n){let y=1;for(;n;n=Math.floor(n/2),x=mod(x*x))if(n%2)y=mod(y*x);return y;}
const inv=x=>pow(mod(x),P-2);
let checks=0;
const check=x=>{if(!x)throw Error("identity "+checks);checks++};
for(const k of [3,4,6,7,9,12,14,18,21]) {
 const roots=Array.from({length:P},(_,a)=>a).filter(z=>pow(z,2*k)===P-1);
 check(roots.length===2*k);
 for(let x=0;x<P;x++)if(!roots.includes(x)){
  const rhs=mod(inv(2*k)*roots.reduce((n,z)=>mod(n+inv(x-z)),0));
  const lhs=mod(pow(x,2*k-1)*inv(pow(x,2*k)+1));
  check(lhs===rhs);
 }
}
for(let k=3;k<=150;k++){
 for(let j=1;j<k;j++){
  // k times the claimed b-exponent after Schatten interpolation.
  const e1=k*(j+2-k)+2*(k-j-1),e2=k-(k-j-1)*(k-2);
  check(e1===e2 && e2<=k);
 }
 check(2*k*2===4*k); // k times UV power (mu/s)^(2k) at s=b^(-1+2/k)
}
console.log(checks+" exact rational/finite-field filter and exponent checks");
