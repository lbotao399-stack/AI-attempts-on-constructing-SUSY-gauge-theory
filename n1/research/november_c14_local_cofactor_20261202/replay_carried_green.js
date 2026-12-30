'use strict';
const check=(x,m)=>{if(!x)throw Error(m)};
const Q=(n,d=1n)=>[BigInt(n),BigInt(d)];
const plus=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const neg=a=>Q(-a[0],a[1]);
const sub=(a,b)=>plus(a,neg(b));
const mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]);
const div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
const inv=a=>div(Q(1),a);
const sq=a=>mul(a,a);
const eq=(a,b)=>a[0]*b[1]===a[1]*b[0];
const lt=(a,b)=>(a[0]*b[1]-a[1]*b[0])*a[1]*b[1]<0n;
const avg=(a,b)=>div(plus(a,b),Q(2));

// One physical quadratic coefficient is indefinite, but its tracked metric is positive.
const D=Q(-1), b=Q(1), c=Q(1,3), E=Q(2), H=plus(D,E);
const M=plus(D,div(sq(b),c)), R=div(b,mul(c,M));
const Dc=div(sub(Q(1),mul(b,R)),c), Hc=plus(Dc,mul(E,sq(R)));
check(eq(Hc,Q(3))&&eq(Dc,Q(-3,2)),'negative retained D');
check(eq(Hc,plus(mul(H,sq(R)),div(sq(sub(Q(1),mul(b,R))),c))),'energy');
check(eq(div(sq(R),Hc),Q(3,4))&&lt(div(sq(R),Hc),inv(H)),'row contraction');
check(eq(inv(plus(c,div(sq(b),H))),Q(3,4))&&lt(Q(3,4),Hc),'variational lower');

const H1=Q(1), H2=Q(4), F1=Q(1), F2=Q(2);
check(eq(div(sq(avg(F1,F2)),avg(H1,H2)),Q(9,10)),'body-averaged row');
check(eq(avg(div(sq(F1),H1),div(sq(F2),H2)),Q(1)),'average precise cost');
check(lt(inv(avg(H1,H2)),avg(inv(H1),inv(H2))),'inverse Jensen');

const d0=Q(2), a1=Q(1,3), a2=Q(1,2), c1=Q(1,3), c2=Q(1,3);
const g1=inv(plus(d0,div(sq(a1),c1))), r1=mul(div(a1,c1),g1);
const d1=div(sub(Q(1),mul(a1,r1)),c1), g2=inv(plus(d1,div(sq(a2),c2)));
const ac=mul(a2,a1), cc=plus(c2,mul(sq(a2),c1));
const g=inv(plus(d0,div(sq(ac),cc)));
check(eq(plus(g1,mul(sq(r1),g2)),g)&&eq(g,Q(15,31)),'exact collapsed contact');

// In normalized h=1 units D0=[[1,-1],[1,1]], penalty p e1e1^T.
// Double it as diag(D0,D0^T) for a charge-compatible skew source problem.
for(const p of [10n,30n,300n]){
 const G=[[Q(1,p+2n),Q(1,p+2n)],[Q(-1,p+2n),Q(p+1n,p+2n)]];
 const r=s=>mul(Q(p),sq(s));
 const hx=sub(Q(1),mul(Q(p),G[0][0]));
 const slack=sub(Q(2),div(r(sub(G[0][0],G[1][0])),hx));
 const contact=sub(plus(G[0][0],G[0][1]),plus(G[1][0],G[1][1]));
 check(eq(slack,Q(4,p+2n))&&eq(contact,Q(2n-p,p+2n)),'exact slack and contact');
 check(lt(slack,neg(contact)),'simultaneous charge-paired budget fails');
}

// Actual flat-toron charged constant channel under the ratio-three calendar.
const L=3n**7n, m=Q(-2n,3n*L-1n);
let d=m;
for(let j=0;j<7;j++){
 check(lt(Q(0),plus(Q(1),d)),'earlier constant channel gap');
 d=div(mul(Q(3),d),plus(Q(1),d));
}
check(eq(d,Q(-1)),'next lifted constant channel zero');
check(lt(neg(m),Q(1,2592)),'bare mass inside advertised compact interval');
