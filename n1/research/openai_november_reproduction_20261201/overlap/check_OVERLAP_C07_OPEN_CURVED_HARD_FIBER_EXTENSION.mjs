let checks=0;
function ck(t,m){if(!t)throw Error(m);++checks}
const I=[1n,0n,0n,0n,1n];
const mul=(a,b)=>[a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
 a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
 a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],
 a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0],a[4]*b[4]];
const inv=a=>[a[0],-a[1],-a[2],-a[3],a[4]];
const ratio=(a,b)=>[a[0]*b[1],a[1]*b[0]];
const add=(a,b)=>[a[0]*b[1]+b[0]*a[1],a[1]*b[1]],le=(a,b)=>a[0]*b[1]<=b[0]*a[1];
const eq=(a,b)=>le(a,b)&&le(b,a);
const qe=(a,b)=>a.slice(0,4).every((x,j)=>x*b[4]===b[j]*a[4]);
const chord=(a,b)=>{let p=mul(a,inv(b));return [2n*(p[4]-p[0]),p[4]]};
const stere=(x,y,z)=>{let r=x*x+y*y+z*z;return [1600n-r,80n*x,80n*y,80n*z,1600n+r]};
for(const N of [6,9,12]){
 const m=t=>(t%N+N)%N,step=(p,mu)=>p.map((t,j)=>m(t+(mu===j)));
 const cell=p=>p.map(t=>Math.floor(t/3));
 const cd=(p,q)=>(p.map((t,j)=>{let d=Math.abs(t-q[j]);return Math.min(d,N/3-d)})).reduce((u,v)=>Math.max(u,v));
 function cfg(p,mu,seed){
  let y=p.map(t=>t%3);
  let F=y[mu]<2&&y.slice(mu+1).every(t=>t===0);
  let retained=y[mu]===2&&y.every((t,j)=>j===mu||t===0);
  let Y=cell(p), q=Y.reduce((a,t,j)=>a+(j+2)*t,9+2*mu);
  let ref=y[mu]===2?stere(BigInt(q%7-3),BigInt((q+mu)%5-2),BigInt((2*q+mu)%7-3)):I;
  if(F||retained)return ref;
  let k=p.reduce((a,t,j)=>a+(3+j)*t,21*mu+seed);
  let v=[0,1,2].map(j=>BigInt((k*(2+j)+j)%7-3));
  return mul(stere(...v),ref);
 }
 function path(root,w,seed){let V=I,x=root;for(let mu of w){V=mul(V,cfg(x,mu,seed));x=step(x,mu)}return [V,x]}
 let roots=[[0,0,0,0],[N-3,N-3,0,N-3]];
 for(let root of roots)for(let mask=0;mask<81;mask++){
  let y=Array.from({length:4},(_,j)=>Math.floor(mask/3**j)%3);
  let x=root.map((t,j)=>m(t+y[j]));
  for(let mu=0;mu<4;mu++){
   let w=y.flatMap((t,j)=>Array(t).fill(j)).concat(mu);
   let seed=mask+N, [orig,arrival]=path(root,w,seed),E=[0n,1n],n=0;
   function swap(k){
    const u=w[k],v=w[k+1];
    ck(u!==v,"nontrivial adjacent swap");
    const [,p]=path(root,w.slice(0,k),seed);
    ck(cd(cell(x),cell(p))<=1,"uniform periodic bounded radius");
    const full=path(root,w,seed)[0];
    const a=mul(cfg(p,u,seed),cfg(step(p,u),v,seed));
    const b=mul(cfg(p,v,seed),cfg(step(p,v),u,seed));
    [w[k],w[k+1]]=[v,u];
    ck(eq(chord(full,path(root,w,seed)[0]),chord(a,b)),"exact gauge chord for elementary plaquette replacement");
    E=add(E,chord(a,b));n++;
   }
   for(let j=w.length-1;j>0&&w[j-1]>mu;j--)swap(j-1);
   if(y[mu]===2){
    let r=w.indexOf(mu);
    for(let k=r-1;k>=0;k--)for(let j=0;j<3;j++)swap(k+j);
   }
   const [ref,fin]=path(root,w,seed);
   ck(fin.toString()===arrival.toString(),"same terminal site and true periodic geometry");
   ck(n<=(y[mu]===2?18:6),"true hard forest elementary swap count");
   ck(qe(ref,y[mu]===2?cfg(root.map((t,j)=>m(t+(j===mu?2:0))),mu,seed):I),"noncommuting curved exact retained reference");
   ck(le(chord(orig,ref),[BigInt(n)*E[0],E[1]]),"finite actual noncommuting plaquette-fill inequality");
  }
 }
}

// Abelian embedded exact stationary recentering: two actual Wilson faces have
// independent coarse angles 3a,a, so the native joint stationary center is -2a.
// Products and directional derivatives use exact rational unit quaternions.
const scale=(v,k)=>[v[0]*k,v[1]];
const neg=([a,b])=>[-a,b];
const sub=(a,b)=>add(a,neg(b));
const x0=a=>[a[0],a[4]], x1=a=>[a[1],a[4]];
const pow=(a,n)=>{let x=I;for(let i=0;i<n;i++)x=mul(x,a);return x};
for(let a=1n;a<13n;a++)for(let b=-11n;b<12n;b++){
  const A=stere(a,0n,0n), U=stere(b,0n,0n);
  const C=inv(pow(A,2)), X=pow(A,3), Y=A;
  const P=mul(C,X), Q=mul(C,Y);
  ck(qe(P,A)&&qe(Q,inv(A)),"exact actual stationary reference faces");
  ck(eq(add(x1(P),x1(Q)),[0n,1n]),"summed native first derivatives cancel exactly");
  const E=add(chord(P,I),chord(Q,I));
  const Enew=add(chord(mul(U,P),I),chord(mul(U,Q),I));
  const D=sub(Enew,E), G=scale(chord(U,I),2n);
  ck(eq(D,[G[0]*A[0],G[1]*A[4]]),"actual recentered action equals cos(a) times auxiliary-flat action");
  ck(eq(sub(G,D),[G[0]*(A[4]-A[0]),G[1]*A[4]]),"curved recentered loss is exact and quadratic in displacement");
  ck(le([0n,1n],D)&&le(D,G),"strict stable curved radial comparison");
}
// Compare two complete, noncommuting adjacent-swap endpoint quotients.
// Prefix conjugates a genuine curved plaquette residual; estimate acquires
// the reference curvature itself, not a volume term.
for(let a=1n;a<=12n;a++)for(let b=-7n;b<=7n;b++){
 let h=stere(a,b,1n), H=stere(b,2n,a), P=stere(a,1n,a), Q=stere(b,1n,1n),
  dh=mul(mul(h,P),inv(h)), dH=mul(mul(H,Q),inv(H));
 let pure=mul(mul(h,Q),inv(h));
 ck(eq(chord(dh,pure),chord(P,Q)),"exact covariant plaquette difference");
 let prod=[chord(Q,I)[0]*chord(h,H)[0],chord(Q,I)[1]*chord(h,H)[1]];
 ck(le(chord(pure,dH),scale(prod,4n)),"prefix transport estimate gains genuine reference curvature");
 ck(le(chord(dh,dH),scale(add(chord(P,Q),scale(prod,4n)),2n)),"relative fill per-swap squared bound");
}
globalThis.curvedCheckCount=checks;

console.log(globalThis.curvedCheckCount);
