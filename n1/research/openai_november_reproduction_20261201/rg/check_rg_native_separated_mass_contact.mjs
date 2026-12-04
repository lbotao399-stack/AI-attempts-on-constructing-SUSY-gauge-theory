// Exact checks of two conjugation orientations, contact trace and endpoint transport.
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return[a/g,b/g];};
const add=([a,b],[c,d])=>Q(a*d+b*c,b*d),mul=([a,b],[c,d])=>Q(a*c,b*d),div=([a,b],[c,d])=>Q(a*d,b*c),cmp=([a,b],[c,d])=>a*d-b*c;
const cp=([a,b])=>Q(a*a,b*b),sum=x=>x.reduce(add,Q(0));
const abs=([a,b])=>Q(a<0n?-a:a,b);
const trace=A=>sum(A.map((r,i)=>r[i]));
const mm=(A,B)=>A.map(r=>B[0].map((_,j)=>sum(r.map((v,k)=>mul(v,B[k][j])))));
let n=0,seed=882;const ck=x=>{if(!x)throw Error("orientation/endpoint identity");n++;};
const r=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return BigInt((seed>>>12)%17)-8n};
for(let trial=0;trial<256;trial++){
 const I=[0,1,2,3,4,5], E=[0,1],F=[4,5],L=I.map(i=>i<2?Q(3,2):i>3?Q(1):Q(5,4));
 const R=I.map(()=>I.map(()=>Q(r(),5))),v=I.map(i=>i<2?Q(r()):Q(0)),w=I.map(i=>i>3?Q(r()):Q(0));
 const plus=R.map((row,i)=>row.map((a,j)=>mul(a,div(L[i],L[j]))));
 const minus=R.map((row,i)=>row.map((a,j)=>mul(a,div(L[j],L[i]))));
 const term=[],P=[],M=[],X=[];
 for(const i of E)for(const j of F){
   const weight=abs(mul(v[i],w[j]));
   term.push(mul(weight,abs(mul(R[i][j],R[j][i]))));
   P.push(mul(weight,cp(plus[i][j])));M.push(mul(weight,cp(minus[j][i])));
   X.push(mul(mul(v[i],w[j]),mul(R[i][j],R[j][i])));
   ck(cmp(R[i][j],mul(Q(2,3),plus[i][j]))===0n);
   ck(cmp(R[j][i],mul(Q(2,3),minus[j][i]))===0n);
 }
 const V=I.map(i=>I.map(j=>i===j?v[i]:Q(0))), W=I.map(i=>I.map(j=>i===j?w[i]:Q(0)));
 ck(cmp(sum(X),trace(mm(mm(mm(R,V),R),W)))===0n);
 ck(cmp(cp(sum(term)),mul(cp(Q(4,9)),mul(sum(P),sum(M))))<=0n);
 // Endpoint factorization comparing four strictly positive but nonconstant history weights.
 const p=I.map(()=>Q(10n+r())),x=I.map(()=>Q(11n+r(),5)),y=I.map(()=>Q(10n+r(),7));
 const xy=x.map((a,i)=>mul(a,y[i])),eta=I.map(()=>Q(100n+r(),100));
 const norm=a=>sum(a.map((t,i)=>mul(p[i],t)));
 const ab=norm(xy.map((a,i)=>mul(a,eta[i]))), ideal=norm(xy), base=sum(p);
 const ratio=div(mul(ab,base),mul(norm(x),norm(y)));
 const cov1=div(mul(ideal,base),mul(norm(x),norm(y)));
 ck(cmp(ratio,mul(Q(92,100),cov1))>=0n&&cmp(ratio,mul(Q(108,100),cov1))<=0n);
 for(let i=0;i<I.length;i++){
  const tilt=mul(eta[i],div(ideal,ab));
  ck(cmp(tilt,Q(92,108))>=0n&&cmp(tilt,Q(108,92))<=0n);
 }
}
console.log(n+" exact weighted inverse-orientation, connected trace and finite endpoint checks");
