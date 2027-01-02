// Exact rational test of log correction exponent identity.
const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
function Q(a,b=1n){if(b===0n)throw Error("division by zero");if(b<0n){a=-a;b=-b}let d=gcd(a,b);return [a/d,b/d]}
const plus=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const neg=a=>[-a[0],a[1]],sub=(a,b)=>plus(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
let count=0;
for(let r=1n;r<=31n;r++)for(let d=2n;d<=35n;d++)for(let i=0n;i<d;i++){
 let rho=Q(1n,r*1000000n),s=mul(rho,Q(i,d)),p=sub(rho,s);
 let lhs=plus(sub(div(Q(1n),rho),div(Q(1n),p)),div(s,mul(rho,rho)));
 let rhs=neg(div(mul(s,s),mul(mul(rho,rho),p)));
 if(lhs[0]!==rhs[0]||lhs[1]!==rhs[1]||rhs[0]>0n)throw Error("identity/positivity mismatch");count++;
}
console.log(count+" exact rational exponent checks");
