// Exact finite AP two-sided low-band trial audit; N=12, n=4, a=2.
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return[a/g,b/g];};
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),inv=a=>Q(a[1],a[0]),div=(a,b)=>mul(a,inv(b)),sq=a=>mul(a,a), Z=Q(0),O=Q(1),scale=(a,n)=>mul(a,Q(n));
const pow=(a,n)=>{let r=O;for(let k=0;k<n;k++)r=mul(r,a);return r;}, sum=a=>a.reduce(add,Z), dot=(a,b)=>sum(a.map((x,i)=>mul(x,b[i])));
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j])), mat=(A,B)=>A.map(r=>tr(B).map(s=>dot(r,s))), gram=A=>mat(tr(A),A), op=(A,B,f)=>A.map((r,i)=>r.map((x,j)=>f(x,B[i][j]))), sc=(A,q)=>A.map(r=>r.map(x=>mul(q,x))), det=A=>sub(mul(A[0][0],A[1][1]),mul(A[0][1],A[1][0]));
const inv2=M=>sc([[M[1][1],neg(M[0][1])],[neg(M[1][0]),M[0][0]]],inv(det(M)));
let checks=0;const ck=(x,t)=>{if(!x)throw Error(t);checks++;}, eq=(a,b)=>sub(a,b)[0]===0n;
const PSD=M=>M[0][0][0]>=0n&&M[1][1][0]>=0n&&eq(M[0][1],M[1][0])&&det(M)[0]>=0n;
const kappa=Q(1,2), e=Q(1,30), alpha=Q(1,6);
const pairs=[[Q(1),Q(1)],[Q(1),Q(1,4)],[Q(1,2),Q(1,2)],[Q(1,2),Q(1,6)]];
const scales=pairs.map(([t,s])=>[mul(pow(mul(t,s),2),div(add(sq(t),sq(s)),Q(2))),mul(pow(mul(t,s),2),div(sub(sq(t),sq(s)),Q(2)))]);
const k=scales.map(([u,v])=>div(v,u)), hi=k.map(x=>sub(x,kappa)[0]>0n);
const native=(U,V)=>op(gram(U),gram(V),add);
const masked=(A,isHi)=>A.map((r,i)=>hi[i]===isHi?r:r.map(()=>Z));
for(let j=1;j<=48;j++){
  const U=[[O,Q(j%4,20)],[Q(2),Q(1)],[Q((j+1)%4,20),O],[Q(1),Q(2)]];
  const X=[[O,Z],[Q(1,100),Q(1,125)],[Z,O],[Q(-1,125),Q(1,100)]];
  const A=U.map((r,i)=>r.map(x=>div(x,scales[i][0]))), Y=X.map((r,i)=>r.map(x=>div(x,scales[i][0])));
  const V=A.map((r,i)=>r.map(x=>mul(x,scales[i][1]))), J=Y.map((r,i)=>r.map(x=>mul(x,scales[i][1])));
  const C=native(U,V), direct=mat(tr(A),A.map((r,i)=>{
    const [t,s]=pairs[i], b=mul(pow(mul(t,s),4),div(add(pow(t,4),pow(s,4)),Q(2)));
    return r.map(x=>mul(x,b));
  }));
  for(let i=0;i<2;i++)for(let k=0;k<2;k++)ck(eq(C[i][k],direct[i][k]),"native AP Gram");
  const G=gram(X), H=mat(tr(X),U), K=gram(J), Qh=gram(masked(X,true));
  ck(PSD(op(K,sc(Qh,sq(kappa)),sub)),"commutator leakage");
  ck(PSD(op(sc(G,sq(mul(kappa,e))),K,sub)),"trial leakage certificate");
  ck(PSD(op(mat(mat(tr(H),inv2(G)),H),sc(C,sq(alpha)),sub)),"actual overlap certificate");
  const low=native(masked(U,false),masked(V,false));
  ck(PSD(op(low,sc(C,sq(sub(alpha,e))),sub)),"low band matrix conclusion");
  const later=mat(tr(A),A.map((r,i)=>{
    const [t,s]=pairs[i];return r.map(x=>mul(x,pow(mul(t,s),6)));
  }));
  const earlierFilter=op(later,sc(C,Q(3,5)),sub); // midpoint secant kappa for Cayley threshold 1/2
  ck(earlierFilter[0][0][0]<0n && earlierFilter[1][1][0]<0n,"trial succeeds where full-source midpoint certificate fails");
}
// Null endpoint has no transfer-separation weight in either map.
const t=Q(1),s=Q(0);
ck(eq(mul(pow(mul(t,s),2),add(sq(t),sq(s))),Z),"null transfer exclusion");
console.log({exactChecks:checks,fixtures:48});
