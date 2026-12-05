// Node.js, no deps. Exact rational arithmetic checks of soft collar Pf budget.
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const Q=(a,b=1n)=>{ a=BigInt(a); b=BigInt(b); if(b===0n)throw Error('zero');if(b<0){a=-a;b=-b}const d=gcd(a,b);return [a/d,b/d] };
const add=(a,b)=>Q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]),neg=a=>Q(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
const sq=a=>mul(a,a), eq=(a,b)=>sub(a,b)[0]===0n, ge=(a,b)=>sub(a,b)[0]>=0n;
const m=(n,k,f)=>Array.from({length:n},(_,i)=>Array.from({length:k},(_,j)=>f(i,j)));
const I=n=>m(n,n,(i,j)=>Q(+(i===j))), tr=A=>m(A[0].length,A.length,(i,j)=>A[j][i]);
const dot=(a,b)=>a.reduce((s,x,i)=>add(s,mul(x,b[i])),Q(0));
const mm=(A,B)=>{const bt=tr(B);return A.map(row=>bt.map(col=>dot(row,col)));};
const plus=(A,B)=>A.map((r,i)=>r.map((x,j)=>add(x,B[i][j])));
const minus=(A,B)=>plus(A,B.map(r=>r.map(neg)));
const idx=n=>Array.from({length:n},(_,i)=>i);
const cut=(A,r,c)=>r.map(i=>c.map(j=>A[i][j]));
function elim(A, inv=false){const n=A.length;if(!n)return Q(1);const eye=I(n), B=A.map((r,i)=>r.concat(inv?eye[i]:[]));let det=Q(1);for(let i=0;i<n;i++){const p=B.findIndex((row,j)=>j>=i&&row[i][0]);if(p<0){if(inv)throw Error('singular');return Q(0)}if(p!==i){[B[p],B[i]]=[B[i],B[p]];det=neg(det)}const d=B[i][i];det=mul(det,d);B[i]=B[i].map(x=>div(x,d));for(let j=0;j<n;j++)if(j!==i){const q=B[j][i];B[j]=B[j].map((x,c)=>sub(x,mul(q,B[i][c])));}}return inv?B.map(r=>r.slice(n)):det;}
function pf(A){if(!A.length)return Q(1);let s=Q(0);for(let j=1;j<A.length;j++){const k=idx(A.length).filter(i=>i!==0&&i!==j);const x=mul(A[0][j],pf(cut(A,k,k)));s=add(s,j%2?x:neg(x));}return s;}
const inv=A=>elim(A,true), equal=(A,B)=>A.every((r,i)=>r.every((x,j)=>eq(x,B[i][j])));
const tens=(A,B)=>m(A.length*B.length,A[0].length*B[0].length,(i,j)=>mul(A[i/B.length|0][j/B[0].length|0],B[i%B.length][j%B[0].length]));
const J=[[Q(0),Q(1)],[Q(-1),Q(0)]], c=n=>tens(I(n),J);
let checks=0;const ck=(ok,tag)=>{if(!ok)throw Error(tag);checks++;};
for(const r of [0,1,3,11]){
 const A0=m(6,6,(i,j)=>{const E=[[r,2,2],[-1,3,-2],[4,-4,1]];return Q(i<3&&j>=3?E[i][j-3]:i>=3&&j<3?-E[j][i-3]:0,3);});
 const R=plus(I(12),tens(A0,I(2))), D=inv(R), C=tens(m(6,6,(i,j)=>Q(i===j?(i<3?1:-1):0)),J);
 ck(equal(plus(D,tr(D)),mm(plus(D,D),tr(D))),'GW');
 const i=[2,3,4,5,8,9,10,11],b=[0,1,6,7];
 const A=inv(cut(D,i,i)), L=mm(A,cut(D,i,b)), E=mm(L,tr(L));
 const Si=cut(R,b,b), Ss=inv(Si), CI=cut(C,i,i), CB=cut(C,b,b), cI=inv(CI),cB=inv(CB);
 const direct=mm(A,cI), bare=mm(Si,cB), odd=mm(minus(Si,I(4)),cB);
 const lift=B=>mm(mm(L,B),tr(L));
 ck(equal(plus(direct,lift(bare)),cut(mm(R,inv(C)),i,i)),'skew Schur signs');
 ck(equal(plus(A,tr(A)),plus(plus(I(8),I(8)),plus(E,E))),'portal escape');
 ck(equal(plus(odd,tr(odd)),m(4,4,()=>Q(0))),'odd skew');
 const p=pf(mm(CB,Ss));
 for(const k of [1,2,3,4])for(let seed=0;seed<8;seed++){
   const X=m(2*k,8,(u,v)=>Q(((u+1)*(v+3)*(seed+1)+3*u*u+seed*v*v+v)%11-5));
   const raw=mul(p,pf(mm(mm(X,lift(odd)),tr(X))));
   const gram=mm(mm(X,E),tr(X));
   ck(ge(elim(gram),sq(raw)),'portal Pf vs Gram');
   if(k>2)ck(eq(raw,Q(0)),'collar rank saturation');
 }
}
console.log('PASS '+checks+' exact finite-dimensional GW, Schur, saturated Pf and Gram checks');
