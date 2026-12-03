// Exact Laurent convolution in the original AP quotient z^N=-1.
import assert from 'node:assert/strict';
function insert(xs,k,v) {
  const n=xs.length;
  const a=Math.floor(k/n);
  xs[k-a*n]+=a%2===0?v:-v;
}
function mul(a,b) {
  const c=a.map(()=>0n);
  for(let i=0;i<a.length;i++)for(let j=0;j<a.length;j++)insert(c,i+j,a[i]*b[j]);
  return c;
}
function at(a,k) { const n=a.length; const q=Math.floor(k/n);return (q%2===0?1n:-1n)*a[k-q*n]; }
const pow=(k)=>2n**BigInt(k);
let checked=0;
for(let n=36;n<=72;n+=3){
 const f=Array(n).fill(0n),g=f.slice(),p=pow(n),den=1n+p;
 for(let r=0;r<n;r++){
  const v=-pow(n-r);
  insert(f,-r-1,v);insert(g,r+1,v);
 }
 const cubic=mul(mul(f,f),g);
 for(let t=1;t<n;t++){
  const z=n-2*t+2;
  const S=pow(Math.max(0,z)),Q=pow(Math.max(0,-z));
  // (4t/3 + 4/9) - 4N/[3(1+2^N)] - (16/9)2^{-(N-2t+2)}.
  const predictedNumerator=(12n*BigInt(t)+4n)*den*S-12n*BigInt(n)*S-16n*den*Q;
  const predictedDenominator=9n*den*S;
  assert.equal(at(cubic,-t)*predictedDenominator,at(f,-t)*den*den*predictedNumerator);
  checked++;
 }
}
console.log(checked+' exact AP Laurent coefficients');
