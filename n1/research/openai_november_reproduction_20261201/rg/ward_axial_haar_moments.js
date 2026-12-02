"use strict";
// Exact rational axial SU(2) Haar heatbath moment bounds.
function gcd(a,b){a=a<0n?-a:a;while(b!==0n){const r=a%b;a=b;b=r;}return a;}
function q(n,d=1n){n=BigInt(n);d=BigInt(d);if(d===0n)throw new Error("zero denominator");if(d<0n){n=-n;d=-d;}const g=gcd(n,d);return [n/g,d/g];}
function add(a,b){return q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);}
function mul(a,b){return q(a[0]*b[0],a[1]*b[1]);}
function div(a,b){return q(a[0]*b[1],a[1]*b[0]);}
function le(a,b){return a[0]*b[1]<=b[0]*a[1];}
const ZERO=q(0),ONE=q(1);
function sphereEven(p,ns){
  let out=ONE, count=0;
  for(const u of [p,...ns])for(let j=0;j<u;j++,count++)out=mul(out,q(2*j+1,2*(count+2)));
  return out;
}
function axialUnnormalized(exponents,s,m){
  if(exponents.length!==4||exponents.some(x=>!Number.isSafeInteger(x)||x<0)||!Number.isSafeInteger(m)||m<0||!le(ZERO,s))throw new Error("bad exponents, truncation, or stiffness");
  if(exponents.slice(1).some(x=>x%2))return [ZERO,ZERO];
  const r=exponents[0], eps=r%2, ns=exponents.slice(1).map(x=>x/2), L=ns.reduce((a,b)=>a+b,0);
  const s2=mul(s,s);let k=eps,p=(r+eps)/2;
  let term=mul(eps?s:ONE,sphereEven(p,ns)),lo=ZERO;
  for(let j=0;j<=m;j++){
    lo=add(lo,term);
    const base=div(s2,q(BigInt(k+1)*BigInt(k+2)));
    term=mul(term,mul(base,q(2*p+1,2*(p+L+2))));k+=2;p++;
  }
  const tailRatio=div(s2,q(BigInt(k+1)*BigInt(k+2)));
  if(le(ONE,tailRatio))throw new Error("increase truncation for geometric tail");
  const tail=div(term,add(ONE,q(-tailRatio[0],tailRatio[1])));
  return [lo,add(lo,tail)];
}
function axialNormalized(exponents,s,m){
  const [a,b]=axialUnnormalized(exponents,s,m), [c,d]=axialUnnormalized([0,0,0,0],s,m);
  return [div(a,d),div(b,c)];
}
if(typeof module!=="undefined")module.exports={q,axialUnnormalized,axialNormalized};
