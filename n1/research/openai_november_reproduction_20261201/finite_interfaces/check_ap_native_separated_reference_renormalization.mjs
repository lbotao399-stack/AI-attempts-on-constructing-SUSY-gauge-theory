let tests=0;
const q=(a,b=1n)=>[BigInt(a),BigInt(b)];
const add=([a,b],[c,d])=>q(a*d+b*c,b*d), sub=([a,b],[c,d])=>q(a*d-b*c,b*d), mul=([a,b],[c,d])=>q(a*c,b*d), div=([a,b],[c,d])=>q(a*d,b*c), pow=([a,b],s)=>q(a**BigInt(s),b**BigInt(s));
const le=([a,b],[c,d])=>a*d<=b*c;
const lt=(a,b)=>!le(b,a);
const ok=(v)=>{if(!v)throw Error("bound");++tests};
const K=(n,j,x)=>div(add(pow(x,j),pow(x,n-j)),add(q(1),pow(x,n)));
for(let n=8;n<=43;n++)for(let den=2;den<=11;den++)for(let num=1;num<=den;num++){
 const x=q(num,den);
 const mid=K(n,Math.floor(n/2),x);
 const r=1+((num+den)%(Math.floor(n/2)-1));
 const ref=K(n,r,x);
 ok(le(mid,ref));
 for(let j=r;j<=Math.floor(n/2);j++){
   const R=div(K(n,j,x),ref), decay=pow(x,j-r);
   ok(le(decay,R));ok(le(R,q(1)));ok(le(R,mul(q(2),decay)));
   ok(le(sub(q(1),R),mul(q(j-r),sub(q(1),x))));
 }
}
const width=q(79,20), fac=div(q(4),pow(width,2));
const coeff=q(608,10000);
ok(lt(mul(coeff,q(6001,1000)),q(365,100)));
ok(lt(q(155,10000),mul(fac,coeff)));
ok(lt(q(356,10000),mul(fac,div(q(542,100),q(39)))));
console.log(tests+" exact reference-clock checks");
