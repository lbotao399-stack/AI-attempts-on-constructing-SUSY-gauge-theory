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

const scale=(A,q)=>A.map(row=>row.map(v=>mul(q,v))), diag=a=>m(a.length,a.length,(i,j)=>i===j?a[i]:Q(0));
const pn=(D,C)=>pf(mm(C,D));
const pcol=(D,C,i,j)=>{ // Ordered cofactor: p(CD) (CD)^-1_ij.
 const M=mm(C,D); if(i===j)return Q(0); const ix=idx(M.length).filter(k=>k!==i&&k!==j);let t=pf(cut(M,ix,ix));return (i<j ? (i+j)%2===0 : (i+j)%2===1)?t:neg(t);
};
const adjpf=(D,C)=>mm(m(D.length,D.length,(i,j)=>pcol(D,C,i,j)),C);
for(let n0=1;n0<=5;n0++){
 const X=[[Q(n0,3),Q(1,2)],[Q(-1,3),Q(3,2)]];
 const G=m(4,4,(i,j)=>i<2&&j>=2?X[i][j-2]:i>=2&&j<2?neg(X[j][i-2]):Q(0));
 const S=tens(G,I(2)),eye=I(8),D=inv(plus(eye,S)),F=minus(eye,D),C=tens(diag([Q(1),Q(1),Q(-1),Q(-1)]),J),P=i=>diag(idx(8).map(j=>Q(+(j===2*i||j===2*i+1))));
 const ch=diag(idx(8).map(j=>Q(j<4?1:-1))), pD=pn(D,C), odd=A=>scale(minus(A,mm(mm(ch,A),ch)),Q(1,2));
 for(const ii of [1,2,3])for(const rr of [Q(1,2),Q(2,3),Q(3,4)])for(const ss of [Q(2,3),Q(3,4),Q(4,5)]){
  const u=sub(Q(1),sq(rr)),v=sub(Q(1),sq(ss)),P1=P(0),P2=P(ii), U=plus(scale(P1,u),scale(P2,v));
  const B=inv(minus(eye,U)), A=minus(B,F), T=plus(F,mm(mm(F,inv(A)),F)); 
  const L=diag(idx(8).map(j=>j<2?rr:j===2*ii||j===2*ii+1?ss:Q(1))), Dl=mm(mm(L,A),L), Li=inv(L);
  const strip=mul(sq(rr),sq(ss)),pstar=mul(strip,pn(A,C));
  ck(equal(T,mm(mm(Li,minus(inv(Dl),eye)),Li)),'restore two sources and exact contact');
  ck(equal(T,mm(S,inv(plus(eye,mm(U,S))))),'Cayley Woodbury');
  ck(eq(pn(Dl,C),pstar),'normalized Pf');
  ck(equal(adjpf(A,C),scale(inv(A),pn(A,C))),'ordered cofactor');
  const kap=ii===1?Q(0):sq(X[0][ii-2]),uv=mul(u,v);
  ck(eq(pstar,mul(pD,add(Q(1),mul(uv,kap)))),'exact body paired coefficient');
  const mixed=plus(scale(S,kap),plus(mm(mm(mm(mm(S,P1),S),P2),S),mm(mm(mm(mm(S,P2),S),P1),S)));
  ck(equal(scale(odd(T),pstar),scale(plus(S,scale(mixed,uv)),pD)),'exact signed odd paired coefficient');
 }
}
{
 const D=diag([Q(0),Q(0),Q(1),Q(1)]),C=tens(I(2),J),F=minus(I(4),D);
 for(const u of [Q(0),Q(1,3),Q(2,3)]){const P=diag([Q(0),Q(0),Q(1),Q(1)]),A=plus(D,scale(P,div(u,sub(Q(1),u))));
   ck(eq(pn(A,C),Q(0)),'invisible Pf body'); 
   const raw=scale(mm(mm(F,adjpf(A,C)),F),sub(Q(1),u));
   ck(equal(raw,diag([Q(1),Q(1),Q(0),Q(0)])),'nonzero restored raw two-leg at Pf zero');
 }
}
console.log('PASS '+checks+' exact rational paired width, restoration and singular cofactor checks');
