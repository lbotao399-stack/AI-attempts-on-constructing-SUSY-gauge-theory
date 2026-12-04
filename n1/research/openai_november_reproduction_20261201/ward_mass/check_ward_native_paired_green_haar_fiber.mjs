// Exact cover block arithmetic and quaternion change of variables.
const mu=[0,0,3,2,1,3,1,2,2,1,3,1,2,3,0,0];
let faces=0,chart=0,checks=0;
for(const dims of [[4,4,4,4],[4,6,4,8],[6,4,6,4]]){
 const [A,B,C,D]=dims,V=A*B*C*D;
 const sites=Array.from({length:V},(_,k)=>dims.map(n=>{const a=k%n;k=Math.floor(k/n);return a;}));
 const id=x=>x[0]+A*(x[1]+B*(x[2]+C*x[3]));
 const to=(x,a)=>x.map((n,b)=>a===b?(n+1)%dims[a]:n);
 const plaquettes=sites.flatMap((x,k)=>Array.from({length:4},(_,a)=>Array.from({length:4},(_,b)=>a<b?[4*k+a,4*id(to(x,b))+a,4*k+b,4*id(to(x,a))+b]:[])).flat().filter(e=>e.length));
 for(const x of [sites[0],sites[V-1],sites[V-3]])for(const a of [1,2,3]){
   const k=id(x),u=4*k+a,v=4*id(to(x,0))+a;
   const shift=mu.indexOf(a)^x.reduce((s,n,i)=>s+((n%2)<<i),0);
   const sel=new Set(sites.map((y,j)=>4*j+mu[shift^y.reduce((s,n,i)=>s+((n%2)<<i),0)]));
   if(!sel.has(u)||sel.has(v))throw Error("cover placement");
   const p=plaquettes.filter(e=>e.includes(v)&&e.includes(u));
   if(p.length!==1)throw Error("additional shared face");
   const before=sel.size;
   for(const e of plaquettes.filter(e=>e.includes(v)&&!e.includes(u)))for(const z of e)sel.delete(z);
   if(before-sel.size>5)throw Error("overlap deletion");
   sel.add(v);
   for(const e of plaquettes){
     const s=e.filter(z=>sel.has(z));
     if(s.length>1&&(s.length!==2||!s.includes(u)||!s.includes(v)))throw Error("not block-disjoint");
     faces++;
   }
   chart++;
 }
}
const P=1000000007n,mod=x=>(x%P+P)%P,add=(a,b)=>a.map((x,i)=>mod(x+b[i])),mul=(a,b)=>{
const [w,x,y,z]=a,[p,q,r,s]=b;
return [w*p-x*q-y*r-z*s,w*q+x*p+y*s-z*r,w*r-x*s+y*p+z*q,w*s+x*r-y*q+z*p].map(mod);};
const bar=([w,x,y,z])=>[w,-x,-y,-z].map(mod),dot=(a,b)=>mod(a.reduce((x,u,i)=>x+u*b[i],0n));
function pow(x,n){let y=1n;for(;n;n>>=1n,x=mod(x*x))if(n&1n)y=mod(x*y);return y;}
let seed=21371;const rand=()=>BigInt(seed=(48271*seed)%2147483647)%P;
const unit=()=>{for(;;){const x=[rand(),rand(),rand()],s=dot(x,x),d=mod(1n+s);if(d){const inv=pow(d,P-2n);return [1n-s,...x.map(y=>2n*y)].map(y=>mod(y*inv));}}};
for(let j=0;j<4096;j++){
 const z=unit(),q=unit(),l=unit(),r=unit(),a=[rand(),rand(),rand(),rand()],b=[rand(),rand(),rand(),rand()];
 const u=mul(z,q),v=q,lam=add(mul(bar(z),a),b);
 if(dot(z,z)!==1n||dot(q,q)!==1n||mul(u,bar(v)).some((x,i)=>x!==z[i]))throw Error("unit product change");
 if(mod(dot(a,u)+dot(b,v))!==dot(lam,q))throw Error("linear staples");
 if(dot(lam,lam)!==mod(dot(a,a)+dot(b,b)+2n*dot(a,mul(z,b))))throw Error("affine Bessel argument");
 // For temporal sides l,r absorb u l v^-1 r^-1 as (r^-1 u l) v^-1.
 if(mul(mul(mul(u,l),bar(v)),bar(r))[0]!==mul(mul(mul(bar(r),u),l),bar(v))[0])throw Error("native side rotation");
 checks+=4;
}
console.log({chart,faces,quaternionChecks:checks});

// Exact independent Pfaffian-Schur evaluation, allowing singular updated precision and B.
function pf(M){
 const n=M.length;if(!n)return 1n;let ans=1n;const A=M.map(r=>r.map(mod));
 for(let k=0;k<n;k+=2){
  let j=k+1;while(j<n&&A[k][j]===0n)j++;
  if(j===n)return 0n;
  if(j!==k+1){[A[j],A[k+1]]=[A[k+1],A[j]];for(const row of A)[row[j],row[k+1]]=[row[k+1],row[j]];ans=-ans;}
  const v=A[k][k+1],w=pow(v,P-2n);ans=mod(ans*v);
  for(let i=k+2;i<n;i++)for(let j=i+1;j<n;j++){A[i][j]=mod(A[i][j]-w*(A[k][i]*A[k+1][j]-A[k][j]*A[k+1][i]));A[j][i]=mod(-A[i][j]);}
 }
 return mod(ans);
}
const matrix=(n,m,f)=>Array.from({length:n},(_,i)=>Array.from({length:m},(_,j)=>f(i,j)));
const sk=(n)=>{const A=matrix(n,n,()=>rand());return matrix(n,n,(i,j)=>mod(A[i][j]-A[j][i]));};
const product=(a,b)=>matrix(a.length,b[0].length,(i,j)=>mod(a[i].reduce((s,x,k)=>s+x*b[k][j],0n)));
const trans=a=>matrix(a[0].length,a.length,(i,j)=>a[j][i]);
let pfChecks=0;
for(let t=0;t<1024;t++){
 const n=2+2*(t%5),r=1+(t%7),B=sk(r),U=matrix(n,r,()=>rand()),J=matrix(n,n,()=>0n),T=matrix(n,n,()=>0n);
 if(t%9===0)for(let j=0;j<r;j++)B[j].fill(0n);
 for(let j=0;j<n;j+=2){const x=rand()||1n,y=pow(x,P-2n);J[j][j+1]=x;J[j+1][j]=mod(-x);T[j][j+1]=mod(-y);T[j+1][j]=y;}
 const UBU=product(product(U,B),trans(U)),M=matrix(n,n,(i,j)=>mod(UBU[i][j]+J[i][j]));
 const G=product(product(trans(U),T),U);
 const C=matrix(2*r,2*r,(i,j)=>i<r&&j<r?B[i][j]:i>=r&&j>=r?G[i-r][j-r]:i+r===j?1n:i===j+r?P-1n:0n);
 if(pf(M)!==mod((r*(r-1)/2%2?-1n:1n)*pf(J)*pf(C)))throw Error("signed Pfaffian Schur");
 pfChecks++;
}
console.log({pfChecks});
