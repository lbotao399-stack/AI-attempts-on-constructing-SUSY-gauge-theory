const q=(a,b=1n)=>[BigInt(a),BigInt(b)], add=([a,b],[c,d])=>q(a*d+b*c,b*d), neg=([a,b])=>q(-a,b), sub=(a,b)=>add(a,neg(b)), mul=([a,b],[c,d])=>q(a*c,b*d), eq=([a,b],[c,d])=>a*d===b*c, ge=([a,b],[c,d])=>a*d>=b*c, sq=a=>mul(a,a), div=([a,b],[c,d])=>q(a*d,b*c);
const one=q(1),val=(t,s)=>add(s,mul(sq(t),sub(one,s)));
let checks=0;
for(let a=1n;a<=32n;a++)for(let b=1n;b<=32n;b++){
 const re=q(a*a,a*a+b*b), im=q(a*b,a*a+b*b), s=add(sq(re),sq(im)), t1=q(1,3),t2=q(2,3);
 if(!eq(re,s))throw Error("defect circle");
 for(const t of [t1,t2]) {
 const pp=add(sq(add(t,mul(sub(one,t),re))),sq(mul(sub(one,t),im)));
 if(!eq(pp,val(t,s)))throw Error("regulator modulus");
 checks++;
 }
 const rho2=add(s,mul(q(1,7),sub(one,s)));
 if(!ge(div(val(t2,s),val(t1,s)),div(val(t2,rho2),val(t1,rho2))))throw Error("finite-pressure factor");
 checks++;
}
console.log(checks+" exact defect-regulator and finite-pressure checks passed");
