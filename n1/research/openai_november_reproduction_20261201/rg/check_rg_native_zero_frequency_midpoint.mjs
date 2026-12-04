const q=(a,b=1n)=>[BigInt(a),BigInt(b)];
const add=([a,b],[c,d])=>[a*d+b*c,b*d], neg=([a,b])=>[-a,b], sub=(x,y)=>add(x,neg(y)), mul=([a,b],[c,d])=>[a*c,b*d], inv=([a,b])=>[b,a], div=(x,y)=>mul(x,inv(y)), pow=([a,b],k)=>[a**BigInt(k),b**BigInt(k)], le=([a,b],[c,d])=>a*d<=b*c;
let checks=0;
for(let N=4;N<=54;N++){
const a=q(10,N*N);
for(let b=1;b<=26;b++)for(let j=0;j<=b;j++){
 const w=q(j,b),h=Math.floor(N/2),one=q(1),k=div(add(pow(w,h),pow(w,N-h)),add(one,pow(w,N)));
 let f,g;
 if(j===b){f=q(N);g=q(0)}
 else{
  f=div(mul(sub(one,pow(w,N)),add(one,w)),mul(add(one,pow(w,N)),sub(one,w)));
  const s=pow(sub(one,w),2);
  g=div(mul(f,s),add(s,mul(q(4),mul(w,a))));
 }
 const base=mul(q(N),k);
 if(!le(base,f)||!le(f,add(base,mul(q(2),g))))throw Error('nearest midpoint sandwich');
 checks+=2;
}}
console.log(checks+' exact rational midpoint/Fourier sandwich inequalities passed');
