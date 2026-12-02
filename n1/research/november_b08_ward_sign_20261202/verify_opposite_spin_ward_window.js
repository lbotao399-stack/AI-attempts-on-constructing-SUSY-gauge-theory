// Exact rational checks for the folded Ward projection and both-arc tail.
// This script evaluates rational transfer models, not a Wilson Haar integral.
const gcd=(a,b)=>b ? gcd(b,a%b) : a<0n ? -a : a;
const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(!b)throw Error('zero divisor');
 const d=gcd(a,b)*(b>0n?1n:-1n);return [a/d,b/d];};
const plus=(x,y)=>Q(x[0]*y[1]+x[1]*y[0],x[1]*y[1]);
const neg=x=>Q(-x[0],x[1]), minus=(x,y)=>plus(x,neg(y));
const mul=(x,y)=>Q(x[0]*y[0],x[1]*y[1]), inv=x=>Q(x[1],x[0]);
const pow=(x,n)=>Q(x[0]**BigInt(n),x[1]**BigInt(n));
const le=(x,y)=>x[0]*y[1]<=y[0]*x[1], eq=(x,y)=>le(x,y)&&le(y,x);
const abs=x=>x[0]<0n?neg(x):x, scale=(a,x)=>mul(Q(a),x);
const sum=x=>x.reduce(plus,Q(0));
const dot=(x,y)=>sum(x.map((a,i)=>mul(a,y[i])));
const gam=x=>[x[0],neg(x[1])];
const det=(x,y)=>minus(mul(x[0],y[1]),mul(x[1],y[0]));
let count=0, sameGapControls=0;
function check(x,ctx){if(!x)throw Error(ctx);count++;}
for(const N of [36,48,60,72,84])for(const R of [4,5,6])for(let seed=0;seed<8;seed++){
 const t=N/3,h2=N-2*t;
 const xs=[[1,1],[1,0],[0,2],[2,-3],[2,-1]];
 const es=[[1,-2],[1,3],[-5,1],[2,2],[0,2]];
 const input=[[1,1],[15,16],[15,16],[3,4],[1,4]];
 const at=input.map(([n,d],j)=>{
   const r=Q(n,d), a=Q(1+((j+3)*(seed+4))%11,5+j);
   const x=xs[j].map((n,i)=>Q(n,1+(seed+i)%3));
   const e=es[j].map((n,i)=>Q(n,1+(seed+2*i)%3));
   const forward=v=>mul(a,pow(r,v-2));
   const w=v=>plus(forward(v),forward(N-v));
   const s=mul(minus(Q(1),pow(r,h2)),inv(plus(Q(1),pow(r,h2))));
   const f=mul(Q(1,2),minus(inv(r),r));
   return {r,x,e,a,s,f,w,forward};
 });
 const corr=(items,v,property)=>sum(items.map(a=>mul(a.w(v),dot(a[property],a[property]))));
 const A=[corr(at,R,'x'),corr(at,R,'e'),corr(at,N-R,'x'),corr(at,N-R,'e')]
   .reduce((a,b)=>le(a,b)?b:a);
 function rows(items){
   const J=g=>sum(items.map(y=>mul(y.w(t),g(y))));
   return [
    [neg(J(a=>mul(a.s,dot(a.x,gam(a.x))))), J(a=>dot(a.x,a.x))],
    [neg(J(a=>mul(mul(a.f,a.s),dot(a.x,a.x)))), J(a=>mul(a.f,dot(a.x,gam(a.x))))],
    [neg(J(a=>mul(mul(a.f,a.s),dot(a.x,a.e)))), J(a=>mul(a.f,dot(a.x,gam(a.e))))]
   ];
 }
 const [C,D,T]=rows(at), W=det(C,D);
 const band=at.filter(a=>eq(a.r,Q(15,16)));
 const weight=(v,i,folded)=>sum(band.map(a=>mul(folded?a.w(v):a.forward(v),mul(a.x[i],a.x[i]))));
 const [b]=band;
 const floor=scale(4,mul(mul(b.f,b.s),mul(weight(t,0,true),weight(t,1,true))));
 check(le(floor,W),'opposite-spin W floor');
 check(le(mul(pow(b.r,t-R),weight(R,0,false)),weight(t,0,true)),'positive band, plus');
 check(le(mul(pow(b.r,t-R),weight(R,1,false)),weight(t,1,true)),'positive band, minus');
 check(le(Q(0),floor),'positive floor');
 const [Cb,Db]=rows(band);
 check(eq(det(Cb,Db),floor)&&le(Q(0),floor)&&!eq(floor,Q(0)), 'single-gap no covariance');
 sameGapControls++;
 for(const rCut of [Q(1,2),Q(7,8),Q(31,32)]){
  const low=at.filter(a=>le(rCut,a.r)), [c,d,tau]=rows(low);
  const z=pow(rCut,t-R-1);
  for(let i=0;i<2;i++){
   check(le(abs(minus(C[i],c[i])),scale(2,mul(A,z))),'ordinary tail');
   check(le(abs(minus(D[i],d[i])),mul(A,z)),'centered tail');
   check(le(abs(minus(T[i],tau[i])),mul(A,z)),'mixed centered tail');
  }
  check(le(abs(minus(det(T,D),det(tau,d))),scale(4,mul(mul(A,A),z))),'numerator split');
  check(le(abs(minus(det(C,T),det(c,tau))),scale(8,mul(mul(A,A),z))),'denominator split');
  check(le(abs(minus(W,det(c,d))),scale(8,mul(mul(A,A),z))),'Wronskian split');
 }
}
if(count!==3840||sameGapControls!==120)throw Error('fixture count');
console.log(count+' exact checks; '+sameGapControls+' one-gap opposite-spin controls');
