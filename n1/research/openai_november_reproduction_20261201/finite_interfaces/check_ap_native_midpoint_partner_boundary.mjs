import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}let d=gcd(a,b);return [a/d,b/d];};
const add=([a,b],[c,d])=>q(a*d+b*c,b*d);
const mul=([a,b],[c,d])=>q(a*c,b*d);
const div=([a,b],[c,d])=>q(a*d,b*c);
const sub=(a,[c,d])=>add(a,[-c,d]);
const pow=([a,b],n)=>q(a**BigInt(n),b**BigInt(n));
const le=([a,b],[c,d])=>a*d<=b*c;
const one=q(1);let n=0;
for(let d=2;d<=22;d++) for(let j=1;j<d;j++){
  const r=q(j,d), R=pow(r,2);
  const aLambda=div(mul(q(2),sub(one,R)),add(one,R));
  const pass=div(mul(q(2),r),add(one,R));
  assert(le(pass,one));n++;
  for(let L=1;L<=18;L++){
    let sum=q(0);for(let i=0;i<L;i++)sum=add(sum,pow(r,2*i+1));
    assert.deepStrictEqual(mul(aLambda,sum),mul(pass,sub(one,pow(R,L))));n++;
    assert.deepStrictEqual(pow(mul(aLambda,sum),2),
      mul(pow(pass,2),pow(sub(one,pow(R,L)),2)));n++;
    const Acos=div(add(one,R),mul(q(2),r));
    const Dplus=mul(Acos,div(q(2),add(one,R)));
    const Dminus=mul(Acos,div(mul(q(2),R),add(one,R)));
    assert.deepStrictEqual(mul(Dplus,Dminus),one);n++;
  }
}
console.log(n+" exact rational checks");
