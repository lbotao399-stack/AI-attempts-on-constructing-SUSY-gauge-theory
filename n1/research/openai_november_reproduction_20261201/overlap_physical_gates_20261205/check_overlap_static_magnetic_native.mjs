// Exact finite-field replay of the static magnetic temporal anticommutator.
// A modular check of native algebra, not a numerical spectral bound or Haar estimate.
const P=1009,I=469,m=x=>((x%P)+P)%P;
function power(x,n){let r=1;for(;n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r}
const inv=x=>{if(!m(x))throw Error("zero denominator");return power(m(x),P-2)};
const mat=(n,f)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>m(f(i,j))));
const id=n=>mat(n,(i,j)=>+(i===j)), add=(a,b,k=1)=>mat(a.length,(i,j)=>a[i][j]+k*b[i][j]);
const sc=(a,k)=>mat(a.length,(i,j)=>k*a[i][j]), tr=a=>mat(a.length,(i,j)=>a[j][i]);
function mul(a,b){const c=mat(a.length,()=>0);for(let i=0;i<a.length;i++)for(let k=0;k<a.length;k++)if(a[i][k])for(let j=0;j<a.length;j++)if(b[k][j])c[i][j]=m(c[i][j]+a[i][k]*b[k][j]);return c}
const kron=(a,b)=>mat(a.length*b.length,(i,j)=>a[Math.floor(i/b.length)][Math.floor(j/b.length)]*b[i%b.length][j%b.length]);
const x=[[0,1],[1,0]],y=[[0,m(-I)],[I,0]],z=[[1,0],[0,m(-1)]],i2=id(2);
const gam=[kron(y,x),kron(y,y),kron(y,z),kron(x,i2)],g5=gam.reduce(mul),G=sc(mul(g5,gam[3]),I);
const N=3, V=N**3,dim=3*V,ids=id(dim), h=inv(2);
let count=0;const check=(a,b,label)=>{for(let i=0;i<a.length;i++)for(let j=0;j<a.length;j++){if(a[i][j]!==b[i][j])throw Error(label+" "+i+" "+j);count++;}};
function rot(t,ax){const d=inv(1+t*t),a=m((1-t*t)*d),b=m(2*t*d),c=m(a*a-b*b),s=m(2*a*b),u=(ax+1)%3,v=(ax+2)%3;const q=id(3);q[u][u]=q[v][v]=c;q[u][v]=m(-s);q[v][u]=s;return q;}
const neighbor=(site,i)=>{const a=N**i,v=Math.floor(site/a)%N;return site+(v+1<N?a:-(N-1)*a)};
function shift(seed,dir,abelian){
 const u=mat(dim,()=>0);
 for(let s=0;s<V;s++){
  let t=m(3+seed*37+s*13+dir*171+s*seed*7);if(m(1+t*t)===0)t=m(t+1);
  const q=rot(t,abelian?2:(s+dir+seed)%3), ss=neighbor(s,dir);
  for(let a=0;a<3;a++)for(let b=0;b<3;b++)u[3*s+a][3*ss+b]=q[a][b];
 }
 return u;
}
for(let seed=1;seed<=6;seed++){
 const abelian=seed%2===0, U=[0,1,2].map(i=>shift(seed,i,abelian));
 for(const q of U)check(mul(q,tr(q)),ids,"adjoint shift orthogonal");
 const w=U.reduce((a,u)=>add(a,add(ids,sc(add(u,tr(u)),m(-h)))),sc(ids,0));
 const S=U.reduce((a,u,i)=>add(a,kron(gam[i],sc(add(u,tr(u),-1),h))),mat(dim*4,()=>0));
 const bigG=kron(G,ids), bigg5=kron(g5,ids), bigI=id(dim*4), t=seed+3,d=inv(1+t*t),c=m((1-t*t)*d),s=m(2*t*d);
 const Hs=mul(bigg5,add(kron(id(4),add(w,ids,m(1-c-1))),S));
 check(mul(bigG,bigG),bigI,"Gamma square");
 check(add(mul(bigG,bigg5),mul(bigg5,bigG)),sc(bigI,0),"Gamma and gamma5");
 check(add(mul(bigG,Hs),mul(Hs,bigG)),sc(bigI,0),"magnetic anticommutator");
 const H=add(Hs,bigG,s);
 check(mul(H,H),add(mul(Hs,Hs),bigI,m(s*s)),"exact squared separation");
 if(abelian){
  for(const u of U){const tcol=rot(7,2);const global=kron(id(V),tcol);check(mul(global,u),mul(u,global),"actual diagonal centralizer");}
 }
}
console.log(count+" exact modular entries");
