const q=(a,b=1n)=>[BigInt(a),BigInt(b)];
const add=([a,b],[c,d])=>[a*d+b*c,b*d], neg=([a,b])=>[-a,b], sub=(x,y)=>add(x,neg(y)), mul=([a,b],[c,d])=>[a*c,b*d], inv=([a,b])=>[b,a], pow=([a,b],k)=>k>=0?[a**BigInt(k),b**BigInt(k)]:[b**BigInt(-k),a**BigInt(-k)], half=x=>mul(x,q(1,2)), div=(x,y)=>mul(x,inv(y));
let n=0; function eq([a,b],[c,d]){if(a*d!==b*c)throw Error('identity');n++}
const arc=(x,k,sgn=1)=>half(add(pow(x,-k),mul(q(sgn),pow(x,k))));
for(let a=1;a<=23;a++)for(let b=1;b<=a;b++){
const y=q(b,a),x=pow(y,2),one=q(1),xc=div(sub(one,x),add(one,x)),common=inv(sub(one,pow(xc,2)));
eq(common,half(add(one,arc(x,1))));
eq(mul(pow(xc,2),common),half(sub(arc(x,1),one)));
eq(mul(q(2),mul(xc,common)),arc(x,1,-1));
for(const j of [1,3])for(const sg of [1,-1]){
 eq(mul(pow(y,-3),half(add(pow(y,3-j),mul(q(sg),pow(y,3+j))))),arc(y,j,sg));
}
eq(mul(pow(y,-3),half(sub(y,pow(y,5)))),arc(y,2,-1));
for(const [w,h] of [[x,6],[y,13]]){
 const s=w===x?1:2, re=pow(w,-h-s), sinh=arc(w,s,-1);
 for(const sg of [1,-1])eq(mul(re,mul(q(1,4),mul(sub(one,pow(w,2*s)),add(one,mul(q(sg),pow(w,2*h)))))),mul(sinh,arc(w,h,sg)));
 eq(mul(re,half(mul(pow(w,h),sub(one,pow(w,2*s))))),sinh);
 for(let j=0;j<=h+s;j++)for(const sg of [1,-1])eq(mul(re,half(add(pow(w,h+s-j),mul(q(sg),pow(w,h+s+j))))),arc(w,j,sg));
}
}
console.log(n + ' exact nearest-clock/common-energy identities passed');
