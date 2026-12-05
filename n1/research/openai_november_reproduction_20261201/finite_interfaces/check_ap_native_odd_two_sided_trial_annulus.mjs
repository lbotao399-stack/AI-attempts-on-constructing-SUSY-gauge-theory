// Exact finite AP two-sided low-band trial audit; N=12, n=4, a=2.
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return[a/g,b/g];};
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),inv=a=>Q(a[1],a[0]),div=(a,b)=>mul(a,inv(b)),sq=a=>mul(a,a), Z=Q(0),O=Q(1),scale=(a,n)=>mul(a,Q(n));
const pow=(a,n)=>{let r=O;for(let k=0;k<n;k++)r=mul(r,a);return r;}, sum=a=>a.reduce(add,Z), dot=(a,b)=>sum(a.map((x,i)=>mul(x,b[i])));
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j])), mat=(A,B)=>A.map(r=>tr(B).map(s=>dot(r,s))), gram=A=>mat(tr(A),A), op=(A,B,f)=>A.map((r,i)=>r.map((x,j)=>f(x,B[i][j]))), sc=(A,q)=>A.map(r=>r.map(x=>mul(q,x))), det=A=>sub(mul(A[0][0],A[1][1]),mul(A[0][1],A[1][0]));
const inv2=M=>sc([[M[1][1],neg(M[0][1])],[neg(M[1][0]),M[0][0]]],inv(det(M)));
let checks=0;const ck=(x,t)=>{if(!x)throw Error(t);checks++;}, eq=(a,b)=>sub(a,b)[0]===0n;
const PSD=M=>M[0][0][0]>=0n&&M[1][1][0]>=0n&&eq(M[0][1],M[1][0])&&det(M)[0]>=0n;

const theta=Q(1,9), mu=Q(7,144), e=Q(1,10), alpha=Q(1,7);
const pairs=[[Q(1),Q(1,2)],[Q(1),Q(1,4)],[Q(1,3),Q(1,6)],[Q(1,2),Q(1,6)],[Q(1,2),Q(1,2)]];
const scales=pairs.map(([t,s])=>[mul(pow(mul(t,s),2),div(add(sq(t),sq(s)),Q(2))),mul(pow(mul(t,s),2),div(sub(sq(t),sq(s)),Q(2)))]);
const q=pairs.map(([t,s])=>sq(div(sub(t,s),add(t,s))));
const outside=q.map(x=>sub(x,Q(1,16))[0]<0n||sub(x,Q(1,4))[0]>0n);
const mask=(A,b)=>A.map((r,i)=>outside[i]===b?r:r.map(()=>Z));
for(let j=1;j<=24;j++){
 const U=[[O,Q(j%4,20)],[Q(2),Q(1)],[Q((j+1)%4,20),O],[Q(1),Q(2)],[Q(1,5),Q(1,4)]];
 const X=[[O,Z],[Q(1,500),Q(1,525)],[Z,O],[Q(-1,525),Q(1,500)],[Q(1,500),Q(1,525)]];
 const A=U.map((r,i)=>r.map(x=>div(x,scales[i][0])));
 const sourceV=A.map((r,i)=>r.map(x=>mul(x,scales[i][1])));
 const Y=X.map((r,i)=>r.map(x=>div(x,sq(add(...pairs[i])))));
 const J=Y.map((r,i)=>r.map(x=>mul(x,sub(sq(sub(...pairs[i])),mul(theta,sq(add(...pairs[i])))))));
 for(let i=0;i<X.length;i++)for(let j=0;j<2;j++)ck(eq(J[i][j],mul(sub(q[i],theta),X[i][j])),"polynomial trial residual");
 const C=op(gram(U),gram(sourceV),add), G=gram(X), H=mat(tr(X),U), K=gram(J);
 ck(PSD(op(K,sc(gram(mask(X,true)),sq(mu)),sub)),"outside-band leakage");
 ck(PSD(op(sc(G,sq(mul(mu,e))),K,sub)),"trial leakage certificate");
 ck(PSD(op(mat(mat(tr(H),inv2(G)),H),sc(C,sq(alpha)),sub)),"original overlap certificate");
 const low=op(gram(mask(U,false)),gram(mask(sourceV,false)),add);
 ck(PSD(op(low,sc(C,sq(sub(alpha,e))),sub)),"positive-gap annulus conclusion");
}
ck(outside.at(-1)&&q.at(-1)[0]===0n,"exact zero excluded");
console.log({exactChecks:checks,fixtures:24});
