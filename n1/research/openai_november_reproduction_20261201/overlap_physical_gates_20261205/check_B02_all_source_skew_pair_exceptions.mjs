const p=1009;
const m=x=>((x%p)+p)%p;
const iv=x=>{if(!m(x))throw Error("zero");let y=1,b=m(x);for(let k=p-2;k;k>>=1,b=m(b*b))if(k&1)y=m(y*b);return y;};
const zero=(n,d=n)=>Array.from({length:n},()=>Array(d).fill(0));
const diag=n=>zero(n).map((r,i)=>r.map((_,j)=>i===j?1:0));
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const mm=(A,B)=>{const T=tr(B);return A.map(r=>T.map(c=>m(r.reduce((a,x,j)=>a+x*c[j],0))));};
const pf=A=>{if(!A.length)return 1;const a=A.map(r=>r.slice());let y=1;for(let j=0;j<a.length;j+=2){const u=a[j].findIndex((x,k)=>k>j&&x!==0);if(u<0)return 0;if(u!==j+1){[a[u],a[j+1]]=[a[j+1],a[u]];for(const r of a)[r[u],r[j+1]]=[r[j+1],r[u]];y=m(-y);}const q=a[j][j+1],t=iv(q);y=m(y*q);for(let k=j+2;k<a.length;k++)for(let l=k+1;l<a.length;l++){a[k][l]=m(a[k][l]+t*(a[j+1][k]*a[j][l]-a[j][k]*a[j+1][l]));a[l][k]=m(-a[k][l]);}}return y;};
const det=A=>{if(!A.length)return 1;const a=A.map(r=>r.slice());let y=1;for(let j=0;j<a.length;j++){const u=a.findIndex((r,k)=>k>=j&&r[j]!==0);if(u<0)return 0;if(u!==j){[a[u],a[j]]=[a[j],a[u]];y=m(-y);}const q=a[j][j],t=iv(q);y=m(y*q);for(let k=j+1;k<a.length;k++){const z=m(a[k][j]*t);for(let l=j;l<a.length;l++)a[k][l]=m(a[k][l]-z*a[j][l]);}}return y;};
const skew=a=>{const A=zero(2*a.length);a.forEach((s,i)=>{A[2*i][2*i+1]=m(s);A[2*i+1][2*i]=m(-s);});return A;};
const border=(A,V)=>{const n=A.length,k=V.length;const B=zero(n+k);for(let j=0;j<n;j++){for(let l=0;l<n;l++)B[j][l]=A[j][l];for(let l=0;l<k;l++){B[j][n+l]=V[l][j];B[n+l][j]=m(-V[l][j]);}}return B;};
let seed=19,checks=0; const rnd=()=>{seed=m(seed*87+375);return seed;};
const eq=(x,y)=>{if(m(x-y))throw Error(JSON.stringify({x,y,checks}));++checks;};
for(let d=2;d<=6;d++)for(let z=0;z<=d;z++)for(let sample=0;sample<24;sample++){
  const n=2*d,U=diag(n);
  // Product of determinant-one rational plane rotations, applied on the left.
  for(let i=0;i<n-1;i++){let r=rnd();if(!m(1+r*r))r=2;let h=iv(1+r*r),c=m((1-r*r)*h),s=m(2*r*h);
    const u=U[i].slice(),v=U[i+1].slice();for(let l=0;l<n;l++){U[i][l]=m(c*u[l]-s*v[l]);U[i+1][l]=m(s*u[l]+c*v[l]);}}
  eq(det(U),1);
  const vals=Array.from({length:d},(_,j)=>j<z?0:(rnd()||1)); 
  const B=skew(vals),M=mm(mm(U,B),tr(U)),p0=vals.reduce((a,b)=>m(a*b),1);
  eq(pf(M),p0);
  for(let k=1;k<=d;k++){
    const V=zero(2*k,n).map(row=>row.map(rnd)),P=mm(V,U);
    const raw=m((k%2?-1:1)*pf(border(M,V)));
    const e=Array.from({length:p-1},(_,j)=>j+1).find(x=>vals.every(s=>m(s*s+x)));
    const h=vals.map(s=>m(s*s*iv(s*s+e)));
    const F=mm(mm(P,skew(vals.map(s=>m(s*iv(s*s+e))))),tr(P));
    const filtered=m(p0*pf(F));
    let sum=0,err=0;
    for(let b=0;b<(1<<d);b++){
      const I=vals.flatMap((s,j)=>((b>>j)&1)?[j]:[]);
      if(I.length!==k)continue;
      const omit=vals.reduce((a,s,j)=>((b>>j)&1)?a:m(a*s),1);
      const selected=P.map(r=>I.flatMap(j=>[r[2*j],r[2*j+1]]));
      const c=m(omit*det(selected)),weight=I.reduce((a,i)=>m(a*h[i]),1);
      sum=m(sum+c);err=m(err+c*(1-weight));
    }
    eq(sum,raw);eq(err,raw-filtered);if(z>k)eq(raw,0);
    if(z===k)eq(raw,m(det(P.map(r=>r.slice(0,2*k)))*vals.slice(k).reduce((a,b)=>m(a*b),1)));
  }
}
console.log(checks+" exact skew cofactor, filter, and zero-stratum checks");
