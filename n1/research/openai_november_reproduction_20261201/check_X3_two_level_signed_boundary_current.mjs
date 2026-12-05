// Exact signed two-level decomposition and actual balanced residual reconstruction.
const p=1000003,m=x=>(x%p+p)%p;
function pow(x,e){let y=1;while(e){if(e%2)y=m(y*x);x=m(x*x);e=Math.floor(e/2)}return y}
const inv=x=>{x=m(x);if(!x)throw Error('zero');return pow(x,p-2)};
const dot=(a,b)=>a.reduce((s,v,i)=>m(s+v*b[i]),0);
const matvec=(A,x)=>A.map(r=>dot(r,x));
const mul=(...xs)=>xs.reduce((a,b)=>m(a*b),1);
let ncheck=0;function eq(a,b){if(m(a)!==m(b))throw Error('mismatch');ncheck++}
for(let n=4;n<=24;n+=2)for(let z=1;z<=101;z++){
 const h=n/2,mu=500+10*n, t=Array.from({length:n},(_,i)=>i%3===0?-1:1),ci=i=>+(i>=h);
 const om=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?200:1+((i+1)*(j+1)*z)%5));
 const sig=om.map((r,i)=>r.map((_,j)=>ci(i)===ci(j)?t[i]*t[j]:(i+j+z)%2===0?1:-1));
 const k=om.map(r=>m(mu-r.reduce((a,b)=>a+b,0)));
 const B=om.map((r,i)=>r.map((w,j)=>mul(w,sig[i][j],inv(mu))));
 const D=B.map((r,i)=>r.map((v,j)=>m(+(i===j)-v)));
 const E=[0,1].map(c=>t.map((v,i)=>ci(i)===c?v:0));
 const ell=E[0].map((v,i)=>m((i+2)*(z+3)+i*i));
 const L=E.map(e=>dot(e,ell)),G=E.map(e=>E.map(f=>dot(e,matvec(D,f))));
 const det=m(G[0][0]*G[1][1]-G[0][1]*G[1][0]);if(!det)continue;
 const q=[mul(inv(det),m(G[1][1]*L[0]-G[0][1]*L[1])),mul(inv(det),m(-G[1][0]*L[0]+G[0][0]*L[1]))];
 const b=E[0].map((v,i)=>m(v*q[0]+E[1][i]*q[1])), Db=matvec(D,b),r=ell.map((v,i)=>m(v-Db[i]));
 eq(dot(b,Db),dot(b,ell));eq(dot(E[0],r),0);eq(dot(E[1],r),0);
 // Uniform complete-cell lower density 1 per ordered edge (mu-coordinate conventions).
 const Jr=om.map((row,i)=>row.map((w,j)=>ci(i)===ci(j)?mul(t[i],m(mul(t[i],r[i])-mul(t[j],r[j])),mu,inv(h),inv(w)):0));
 const J0=om.map((row,i)=>row.map((w,j)=>m(b[i]-sig[i][j]*b[j])));
 let cross=0,cost=0,coarse=0,total=0;
 for(let i=0;i<n;i++){
  let v=0,v0=0;
  for(let j=0;j<n;j++){
   eq(Jr[j][i],-sig[i][j]*Jr[i][j]);v=m(v+mul(om[i][j],Jr[i][j],inv(mu)));
   v0=m(v0+mul(om[i][j],J0[i][j],inv(mu)));
   cross=m(cross+mul(om[i][j],J0[i][j],Jr[i][j],inv(2*mu)));
   cost=m(cost+mul(om[i][j],Jr[i][j],Jr[i][j],inv(2*mu)));
   coarse=m(coarse+mul(om[i][j],J0[i][j],J0[i][j],inv(2*mu)));
   total=m(total+mul(om[i][j],m(J0[i][j]+Jr[i][j]),m(J0[i][j]+Jr[i][j]),inv(2*mu)));
  }
  eq(v,r[i]);eq(v0+mul(k[i],b[i],inv(mu)),Db[i]);
  coarse=m(coarse+mul(k[i],b[i],b[i],inv(mu)));
  total=m(total+mul(k[i],b[i],b[i],inv(mu)));
 }
 eq(cross,0);eq(coarse,dot(b,Db));eq(total,cost+coarse);
 const Bv=matvec(B,b),low=E.map(e=>dot(e,Bv)),normH=m(dot(Bv,Bv)-(low.reduce((a,v)=>m(a+v*v),0))*inv(h));
 const high=Bv.map((v,i)=>m(v-mul(t[i],low[ci(i)],inv(h))));
 eq(normH,dot(high,high));
}
console.log('passed '+ncheck+' exact cell solve, residual orientation-divergence, orthogonality and hidden covariance assertions');

// passed 301081 exact cell solve, residual orientation-divergence, orthogonality and hidden covariance assertions
