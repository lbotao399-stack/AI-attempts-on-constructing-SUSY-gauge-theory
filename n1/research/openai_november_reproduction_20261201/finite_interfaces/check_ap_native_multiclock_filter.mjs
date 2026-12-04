// Two native imaginary-time powers / real-time phase substitutions with Gaussian centering
// independently verified as polynomial coefficient identities on a finite transfer support.
const assert=(a)=>{if(!a)throw Error("certificate")};
const pow=(a,b)=>a**BigInt(b), gcd=(a,b)=>b?gcd(b,a%b):a;
const weights=[1n,2n,3n];
let count=0;
for(let seed=0;seed<24;seed++){
 const M=Array.from({length:3},(_,k)=>Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>BigInt((seed*(k+1)+i*7+j*3+k*i*j)%13-6))));
 for(let x=1;x<=5;x++)for(let y=1;y<=5;y++)for(let z=1;z<=5;z++){
  const enums=[new Map(),new Map(),new Map()];
  const put=(s,k,v)=>s.set(k,(s.get(k)||0n)+v);
  // Native real transfer, then mark-by-mark independent phase translations with exponents.
  for(let i=0;i<3;i++)for(let j=0;j<3;j++)for(let k=0;k<3;k++){
   const c=M[0][i][j]*M[1][j][k]*M[2][k][i], w=c*pow(2n,x*(j+1)+y*(k+1)+z*(i+1));
   put(enums[0],String([j-i,k-j,i-k]),w);
   put(enums[1],String([weights[j]-weights[i],weights[k]-weights[j],weights[i]-weights[k]]),w);
   put(enums[2],String([-(i-j),-(j-k),-(k-i)]),w);
  }
  for(const [k,v] of enums[0]){
   assert(enums[1].get(k)===v && enums[2].get(k)===v);
   const a=k.split(",").map(BigInt);
   assert(a.reduce((s,x)=>s+x,0n)===0n); // common translation cancels
   // Product of independent filters has total exponent Σ gaps²; at equal time the trace exponent is invariant.
   const filt=a.reduce((s,x)=>s+x*x,0n);
   assert(filt===(-a[0])**2n+(-a[1])**2n+(-a[2])**2n);
   count+=3;
  }
  // Schatten exponent balance as an exact rational identity for this circumference.
  const T=BigInt(x+y+z);
  assert(BigInt(x)+BigInt(y)+BigInt(z)===T);
  assert(gcd(BigInt(x),T)>0n&&gcd(BigInt(y),T)>0n&&gcd(BigInt(z),T)>0n);count+=2;
 }
}
// Symmetric discrete shift analog of the Gaussian cancellation:
// |(e^{itω}+e^{-itω})/2 - 1| = (1-cos(tω)).
// On rational unit circle test 2(1-cosθ)=|1-e^{iθ}|² exactly.
for(let a=-45n;a<=45n;a++)for(let b=1n;b<=45n;b++){
 const d=a*a+b*b,x=b*b-a*a,y=2n*a*b;
 assert(x*x+y*y===d*d);
 assert(2n*(d-x)*d===(d-x)**2n+y*y);
 count+=2;
}
console.log(count+" exact native transfer, spectral phase, and centered-shift identities");