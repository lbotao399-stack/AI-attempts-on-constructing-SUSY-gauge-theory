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

function sub(a,b){return add(a,q(-b[0],b[1]));}
function absq(a){return a[0]<0n?q(-a[0],a[1]):a;}
function neg(a){return q(-a[0],a[1]);}
function powq(a,n){let x=ONE;for(let i=0;i<n;i++)x=mul(x,a);return x;}
function fact(n){let a=1n;for(let i=2;i<=n;i++)a*=BigInt(i);return a;}
function radialDerivative(squared,b,m){
 if(!Number.isSafeInteger(b)||b<0||!Number.isSafeInteger(m)||m<0||!le(ZERO,squared))throw Error("bad order or stiffness");
 let a=q(1n,4n**BigInt(b)*fact(b+1)),lo=ZERO;
 for(let j=0;j<=m;j++){lo=add(lo,a);a=mul(a,div(squared,q(4n*BigInt(j+1)*BigInt(b+j+2))));}
 const cap=div(squared,q(4n*BigInt(m+2)*BigInt(b+m+3)));
 if(le(ONE,cap))throw Error("increase truncation for radial tail");
 return [lo,add(lo,div(a,sub(ONE,cap)))];
}
function cartesianUnnormalized(alpha,h,m){
 if(alpha.length!==4||h.length!==4||alpha.some(x=>!Number.isSafeInteger(x)||x<0))throw Error("bad field or exponent");
 if(alpha.some((x,i)=>x%2&&h[i][0]===0n))return [ZERO,ZERO];
 const norm2=h.reduce((s,x)=>add(s,mul(x,x)),ZERO),d=alpha.reduce((x,y)=>x+y,0);
 let lo=ZERO,hi=ZERO,cache=new Map();
 function walk(i,b,coef){
   if(i===4){
      if(!cache.has(b))cache.set(b,radialDerivative(norm2,b,m));
      const [L,U]=cache.get(b);lo=add(lo,mul(coef,L));hi=add(hi,mul(coef,U));return;
   }
   const a=alpha[i];
   for(let k=0;k<=a/2;k++){
     const p=a-2*k;
     const c=mul(q(fact(a)*2n**BigInt(p),fact(p)*fact(k)),powq(absq(h[i]),p));
     if(c[0]!==0n)walk(i+1,b-k,mul(coef,c));
   }
 }
 walk(0,d,ONE);
 const minus=alpha.reduce((n,a,i)=>n+(h[i][0]<0n?a:0),0)%2!==0;
 return minus?[neg(hi),neg(lo)]:[lo,hi];
}
function cartesianNormalized(alpha,h,m){
 const [a,b]=cartesianUnnormalized(alpha,h,m),[c,d]=cartesianUnnormalized([0,0,0,0],h,m);
 return a[0]>=0n?[div(a,d),div(b,c)]:[div(a,c),div(b,d)];
}
if(typeof module!=="undefined")module.exports={q,radialDerivative,cartesianUnnormalized,cartesianNormalized};
