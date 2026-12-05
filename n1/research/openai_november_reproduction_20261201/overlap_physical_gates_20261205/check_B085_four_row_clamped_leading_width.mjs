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

const diag=a=>m(a.length,a.length,(i,j)=>i===j?a[i]:Q(0));
const n=8, all=idx(n), eye=I(n),C=tens(diag([Q(1),Q(1),Q(-1),Q(-1)]),J);
const clamp=(D,i,j)=>{const F=new Set([2*i,2*i+1,2*j,2*j+1]);return m(n,n,(p,q)=>F.has(p)||F.has(q)?Q(+(p===q)):D[p][q]);};
function value(D, rs,v){
 const u=rs.map(r=>mul(r,v));const d=u.map(r=>sub(Q(1),r));
 const B=diag(all.map(i=>div(Q(1),d[i>>1]))), A=minus(plus(D,B),eye);
 return mul(pf(mm(C,A)),d.reduce(mul,Q(1)));
}
for(let s=0;s<12;s++){
 const M=[[Q(s+1,3),Q(1,2)],[Q(-1,3),Q(s+2,3)]];
 const A0=m(4,4,(i,j)=>i<2&&j>=2?M[i][j-2]:i>=2&&j<2?neg(M[j][i-2]):Q(0));
 const D=s<8?inv(plus(eye,tens(A0,I(2)))):diag(all.map(i=>Q(+(s===11?false:s%2===0?i>=4:i===2||i===3||i===6||i===7))));
 const p0=pf(mm(C,D));
 for(let seed=1;seed<=8;seed++){
  const rs=[Q(seed,9),Q(1,2),Q(seed%4+1,5),Q(3,5)]; let c=Q(0);
  for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
   const p=pf(mm(C,clamp(D,i,j))); const ci=sub(p,p0);
   ck(ge(ci,Q(0)),'positive four-row coefficient');
   for(const v of [Q(1,3),Q(2,3)]){const ij=rs.map((r,k)=>(k===i||k===j)?r:Q(0));ck(eq(value(D,ij,v),add(p0,mul(sq(v),mul(mul(rs[i],rs[j]),ci)))),'pair interpolation incl singular');}
   c=add(c,mul(mul(rs[i],rs[j]),ci));
  }
  const v=Q(1,3),w=Q(2,3),u=Q(1,5), a=div(sub(value(D,rs,v),p0),sq(v)), b=div(sub(value(D,rs,w),p0),sq(w));
  const c4=div(sub(b,a),sub(sq(w),sq(v))), c2=sub(a,mul(sq(v),c4));
  ck(eq(c,c2),'native four-row sum equals squared-width coefficient');
  const Au=div(sub(value(D,rs,u),p0),sq(u));
  ck(ge(Au,c),'tail positivity');
  ck(ge(add(c,mul(sq(div(u,v)),sub(a,c))),Au),'extra higher-tail attenuation');
 }
}
console.log('PASS '+checks+' exact four-row coefficient and positive tail comparisons');
