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

const tneg=A=>tr(A).map(x=>x.map(neg)), block=(A,B,C,D)=>A.map((r,i)=>r.concat(B[i])).concat(C.map((r,i)=>r.concat(D[i])));
const twoZero=m(2,2,()=>Q(0)), skew=(n,f)=>m(n,n,(i,j)=>i===j?Q(0):i<j?f(i,j):neg(f(j,i)));
let zeros=0;
for(const n of [4,6,8])for(let q0=2;q0<n;q0+=2)for(let l=0;l<36;l++){
 const base=tens(I(n/2),J), C=m(n,n,(i,j)=>Q(i===j?1:j<i?((i+j+3)*(l+1))%5-2:0)),A=mm(mm(C,base),tr(C));
 const U=m(n,q0,(i,j)=>Q(+(i===j))),ut=tr(U),G=mm(mm(ut,inv(A)),U);
 const sg=l%3===0?-1:1;
 // Cases with unit A and exact canceling first skew block are mixed with nonsingular outputs.
 const A0=l%6===0?base:A, GG=mm(mm(ut,inv(A0)),U);
 const j0=tens(diag(idx(q0/2).map(i=>Q(i===0?sg:2+i))),J), W=inv(j0),K=plus(W,GG);
 const R=m(q0,2,(i,j)=>Q(((i+1)*(l+1)+(j+2)*(i*i+j))%7-3)), V=mm(U,R), target=plus(A0,mm(mm(U,j0),ut));
 const ref=pf(A0),raw=pf(block(target,V,tneg(V),twoZero));
 const R0=mm(GG,R),B=mm(W,R).map(row=>row.map(neg)),C0=mm(mm(tr(R),W),R);
 const v1=pf(block(K,R0,tneg(R0),mm(tr(R),R0)));
 const v2=pf(block(K,B,tneg(B),C0));
 ck(eq(div(raw,ref),div(v1,pf(W))),'direct square border');
 ck(eq(v1,v2),'precompute widths only');
 let ans=mul(pf(K),C0[0][1]);
 for(let i=0;i<q0;i++)for(let j=i+1;j<q0;j++)ans=add(ans,mul(sub(mul(B[i][0],B[j][1]),mul(B[j][0],B[i][1])),pcol(K,I(q0),i,j)));
 ck(eq(v2,ans),'ordered minors all source pairs');
 if(eq(pf(target),Q(0))&&!eq(raw,Q(0)))zeros++;
}
if(zeros===0)throw Error("missing source saturation");
console.log([checks,zeros]);
