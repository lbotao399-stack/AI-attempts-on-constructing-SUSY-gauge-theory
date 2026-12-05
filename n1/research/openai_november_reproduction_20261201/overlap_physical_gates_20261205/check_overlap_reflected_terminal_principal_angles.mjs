// Rational principal-angle blocks, independent of source sign/pressure hypotheses.
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);let d=gcd(a,b);return[a/d,b/d];};
const add=([a,b],[c,d])=>q(a*d+b*c,b*d),neg=([a,b])=>q(-a,b),sub=(a,b)=>add(a,neg(b)),mul=([a,b],[c,d])=>q(a*c,b*d),div=([a,b],[c,d])=>q(a*d,b*c),eq=(a,b)=>sub(a,b)[0]===0n;
const one=q(1),sq=a=>mul(a,a);
let n=0;
for(let a=0;a<=15;a++)for(let b=a+1;b<=18;b++)for(let k=1;k<=12;k++)for(let i=0;i<=9;i++){
 const z=q(a,b),c=div(sub(one,sq(z)),add(one,sq(z))),s=div(add(z,z),add(one,sq(z))),t=q(k,23),v=q(i,9),u=sub(one,v);
 if(!eq(add(sq(c),sq(s)),one))throw Error('angle');
 const A=add(one,mul(t,add(u,mul(v,sq(c))))),D=add(one,mul(t,mul(v,sq(s)))),B=mul(t,mul(v,mul(c,s)));
 const det=sub(mul(A,D),sq(B));
 if(!eq(det,add(add(one,t),mul(sq(t),mul(v,mul(u,sq(s)))))))throw Error('det');
 const s2=add(add(sq(sub(one,sq(c))),sq(sq(s))),add(sq(mul(c,s)),sq(mul(c,s))));
 if(!eq(s2,add(sq(s),sq(s))))throw Error('HS');
 n+=3;
}
console.log('PASS '+n+' exact paired principal-angle algebra comparisons');
