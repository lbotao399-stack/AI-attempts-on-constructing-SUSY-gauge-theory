// Exact gapped one-sided Chebyshev inverse tests.
const bg=(a,b)=>b?bg(b,a%b):a<0n?-a:a;
function q(a,b=1){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}if(!b)throw Error("zero denominator");const n=bg(a,b);return[a/n,b/n];}
const P=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),N=a=>[-a[0],a[1]],S=(a,b)=>P(a,N(b)),M=(a,b)=>q(a[0]*b[0],a[1]*b[1]),D=(a,b)=>q(a[0]*b[1],a[1]*b[0]),C=(a,b)=>a[0]*b[1]-b[0]*a[1];
const z=q(0),o=q(1),t=q(2);
function cheb(n,x){let a=o,b=x;for(let j=1;j<n;j++)[a,b]=[b,S(M(M(t,x),b),a)];return n?b:a;}
let checks=0;const a0=(x,m)=>{if(!x)throw Error(m);checks++;};
for(const [a,b] of [[q(589,1000),q(64)],[q(1),q(2)],[q(1,9000),q(32)],[q(3,2),q(27,16)]]){
 const map=x=>D(S(P(b,a),M(t,x)),S(b,a));
 for(let n=1;n<=24;n++){
  const den=P(o,cheb(n,map(z))),eps=D(t,den);
  const r=x=>D(P(o,cheb(n,map(x))),den);
  a0(C(r(z),o)===0n,"removed constant");
  a0(C(r(a),eps)===0n,"extremal endpoint");
  for(let i=0;i<=29;i++){
   const u=P(a,M(S(b,a),q(i,29))),rr=r(u),g=D(S(o,rr),u);
   a0(C(rr,z)>=0n&&C(rr,eps)<=0n,"one-sided residual");
   a0(C(g,z)>=0n&&C(g,D(o,u))<=0n,"inverse enclosure");
   a0(C(M(g,u),S(o,rr))===0n,"polynomial relation");
  }
 }
}
console.log({exactChecks:checks,chains:4});
