// Exact tests of the global rank-two raw-numerator coefficient and target geometry.
let checks=0;
for(const p of [1009,1013,1019]){
 const m=x=>(x%p+p)%p, eq=(a,b)=>{if(m(a-b)!==0)throw Error(a+" != "+b);checks++;};
 const add=(a,b)=>m(a+b), mul=(a,b)=>m(a*b);
 const ip=a=>{if(!m(a))throw Error("zero pivot");let e=p-2,b=m(a),v=1;for(;e;e>>=1,b=mul(b,b))if(e&1)v=mul(v,b);return v;};
 const sum=(n,f)=>{let s=0;for(let i=0;i<n;i++)s=add(s,f(i));return s;};
 const mat=(n,f)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>m(f(i,j))));
 const pf=A=>A.length===0?1:sum(A.length-1,j=>{const k=j+1;return (j%2?-1:1)*mul(A[0][k],pf(A.filter((_,i)=>i!==0&&i!==k).map(r=>r.filter((_,i)=>i!==0&&i!==k))));});
 function invdet(A){
   const n=A.length,B=A.map((r,i)=>[...r,...Array.from({length:n},(_,j)=>+(i===j))]);let d=1;
   for(let j=0;j<n;j++){
    const k=B.findIndex((r,i)=>i>=j&&r[j]);if(k<0)return [null,0];
    if(k!==j){[B[j],B[k]]=[B[k],B[j]];d=m(-d);}
    d=mul(d,B[j][j]);const b=ip(B[j][j]);
    B[j]=B[j].map(x=>mul(x,b));
    for(let i=0;i<n;i++)if(i!==j&&B[i][j]){const c=B[i][j];B[i]=B[i].map((x,t)=>m(x-c*B[j][t]));}
   }
   return [B.map(r=>r.slice(n)),d];
 }
 const product=(A,B)=>mat(A.length,(i,j)=>sum(A.length,k=>mul(A[i][k],B[k][j])));
 for(let f=0;f<48;f++){
  const n=2+2*(f%4);
  // Distinct site-coordinate source packets: don't identify the two factors.
  const A=mat(n,(i,j)=>i===j?0:i>j?-((11*j+19*i+7*j*i+f)**2+j*j*i+19):((11*i+19*j+7*i*j+f)**2+i*i*j+19));
  const [AI,detA]=invdet(A), q=pf(A); if(!AI)continue;
  eq(q*q,detA);
  const u=Array.from({length:n},(_,i)=>m((i+3*f+2)**3+9*i));
  const v=Array.from({length:n},(_,i)=>m((3*i+f+8)**2+7*i*f));
  const S=mat(n,(i,j)=>u[i]*v[j]-v[i]*u[j]);
  const coeff=mul(q,sum(n,i=>v[i]*sum(n,j=>AI[i][j]*u[j])));
  for(const z of [-9,-1,1,2,13]){
   const B=mat(n,(i,j)=>A[i][j]+z*S[i][j]);
   const b=pf(B), [_,detB]=invdet(B);
   eq(b,q+z*coeff);eq(b*b,detB);
   const R=product(AI,B);
   const [__,detR]=invdet(R);
   eq(detB,detA*detR);
  }
 }
 const qm=(a,b)=>[
  a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
  a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
  a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],
  a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]].map(m);
 const qbar=a=>a.map((v,i)=>m(i?-v:v));
 const qdist=(a,b)=>sum(4,i=>mul(a[i]-b[i],a[i]-b[i]));
 const stereo=a=>{const d=sum(3,i=>mul(a[i],a[i])), di=ip(1+d);return [mul(1-d,di),...a.map(x=>mul(2*x,di))];};
 for(let i=1;i<=350;i++){
  const raw=[[i,i+1,3*i],[2*i,7,i+2],[i+2,i+5,-3],[i+8,2-i,5*i]];
  if(raw.some(a=>!m(1+sum(3,j=>mul(a[j],a[j])))))continue;
  const [l,u,v,r]=raw.map(stereo);
  const T=q=>qm(qm(l,q),r);
  eq(qdist(T(u),T(v)),qdist(u,v));
  eq(qdist(T(qbar(u)),T(qbar(v))),qdist(u,v));
  eq(qdist(T(u),[1,0,0,0]),2*(1-T(u)[0]));
 }
}
console.log(checks+" exact Pfaffian coefficient, relative determinant and target-angle identities passed.");