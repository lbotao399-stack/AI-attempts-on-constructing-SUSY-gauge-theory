const P=1009,mod=x=>((x%P)+P)%P;let n=0;const ck=x=>{if(!x)throw Error("check "+n);n++};
const add=([a,b],[c,d])=>[mod(a+c),mod(b+d)],neg=([a,b])=>[mod(-a),mod(-b)],sub=(a,b)=>add(a,neg(b));
const mul=([a,b],[c,d])=>[mod(a*c-b*d),mod(a*d+b*c)],cc=([a,b])=>[a,mod(-b)],sc=([a,b],c)=>[mod(c*a),mod(c*b)],eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
function iv(x){x=mod(x);if(!x)throw Error("zero");let a=x,b=P-2,r=1;while(b){if(b&1)r=mod(r*a);a=mod(a*a);b>>=1}return r}
const ci=z=>sc(cc(z),iv(mul(z,cc(z))[0]));
for(let s=1;s<=3000;s++){
 let z=[mod(7*s+4),mod(13*s+5)], A=[mod(3*s+2),mod(2*s+1)], B=[mod(11*s+6),mod(s+7)];const t=mul(z,cc(z))[0];
 if(t){const x=add(mul(A,ci(z)),mul(B,ci(cc(z))));ck(mod(t*x[0])===mul(add(A,cc(B)),cc(z))[0]);}
 const phase=[mod(8*s+2),mod(5*s+1)],u=[mod(7*s+11),mod(3*s+2)],v=[mod(17*s+3),mod(s+19)],r=mod(19*s+15);
 const F=(a,b)=>sub(mul(phase,a),sc(mul(phase,cc(b)),r))[0];
 let plus=F(u,v),minus=F(cc(u),cc(v));
 ck(mod(plus+minus)===mod(2*phase[0]*(u[0]-r*v[0])));
 ck(mod(plus-minus)===mod(-2*phase[1]*(u[1]+r*v[1])));
}
if(typeof console!=="undefined")console.log(n+" exact identities");n