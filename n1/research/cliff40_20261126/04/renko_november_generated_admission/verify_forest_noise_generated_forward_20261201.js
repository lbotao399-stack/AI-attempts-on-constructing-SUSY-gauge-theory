
const G=[];
for(let i=0;i<4;i++)for(const s of [-2,2]){let a=[0,0,0,0];a[i]=s;G.push(a)}
for(let mask=0;mask<16;mask++)G.push(Array.from({length:4},(_,i)=>((mask>>i)&1)?1:-1));
const I=[2,0,0,0], N=BigInt(G.length);
function mul(a,b){let [w,x,y,z]=a,[u,v,s,t]=b;const r=[w*u-x*v-y*s-z*t,w*v+x*u+y*t-z*s,w*s-x*t+y*u+z*v,w*t+x*s-y*v+z*u]; if(r.some(x=>x%2))throw Error("not closed");return r.map(x=>x/2)}
const inv=a=>[a[0],-a[1],-a[2],-a[3]];
const prod=xs=>xs.reduce(mul,I);
const rot=q=>Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>{let e=[0,0,0,0];e[j+1]=2;return mul(mul(q,e),inv(q))[i+1]/2}));
const rs=G.map(rot), rr=new Map(G.map((g,i)=>[g.join(","),rs[i]]));
const R=q=>rr.get(q.join(","));
const tr=A=>A.reduce((s,r,i)=>s+r[i],0), T=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const MM=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,a,i)=>s+a*B[i][j],0)));
const zero=()=>Array.from({length:3},()=>[0n,0n,0n]);
const eq=(a,b,msg)=>{if(JSON.stringify(a,(k,v)=>typeof v==="bigint"?v.toString():v)!==JSON.stringify(b,(k,v)=>typeof v==="bigint"?v.toString():v))throw Error(msg)};
let ortho=0;
for(let i=0;i<3;i++)for(let j=0;j<3;j++)for(let k=0;k<3;k++)for(let l=0;l<3;l++){
 const s=rs.reduce((s,A)=>s+A[i][j]*A[k][l],0);
 if(3*s!==(i===k&&j===l?24:0))throw Error("adj Schur");ortho++;
}
for(let i=0;i<4;i++)for(let j=0;j<4;j++){
 const s=G.reduce((s,a)=>s+a[i]*a[j],0);if(s!==(i===j?24:0))throw Error("quat covariance");ortho++;
}
const h=(v,p,gx,gy)=>prod([v,gy,inv(p),inv(gx)])[0]; // twice halftrace
function all(n,fn,x=[]){if(x.length===n)return fn(x);for(const g of G)all(n,fn,[...x,g])}
let loops=0,paths=0,trees=0,chords=0,proper=0;
const D=[[2,-1,3],[4,2,0],[1,2,-3]];
for(let z=0;z<3;z++){
 const V=Array.from({length:4},(_,i)=>G[(z*7+i*5+3)%24]);
 const P=Array.from({length:4},(_,i)=>G[(z*3+i*7+8)%24]);
 let sum=0n;const sub=new Array(16).fill(0n);
 all(4,g=>{const a=V.map((v,i)=>h(v,P[i],g[i],g[(i+1)%4]));for(let mask=0;mask<16;mask++){let v=1n;for(let i=0;i<4;i++)if(mask>>i&1)v*=BigInt(a[i]);sub[mask]+=v}sum+=a.reduce((p,v)=>p*BigInt(v),1n)});
 eq(sum*4n**4n, BigInt(prod(V)[0]*inv(prod(P))[0])*2n**4n*N**4n,"cycle");
 for(let m=1;m<15;m++){eq(sub[m],0n,"leaf");proper++}loops++;
 for(let ell=1;ell<=3;ell++){
  const v=V.slice(0,ell),p=P.slice(0,ell), A=zero(), B=zero();let Z=0n;
  all(ell+1,g=>{let e=1n,w=1n;for(let i=0;i<ell;i++){let q=h(v[i],p[i],g[i],g[i+1]);e*=BigInt(q*q);w*=BigInt((3+q)**2)}let F=MM(MM(R(g[0]),D),T(R(g[ell])));for(let i=0;i<3;i++)for(let j=0;j<3;j++){A[i][j]+=e*BigInt(F[i][j]);B[i][j]+=w*BigInt(F[i][j])}Z+=w});
  const C=MM(D,R(inv(prod(p)))), X=R(prod(v)), d=BigInt(tr(C));
  for(let i=0;i<3;i++)for(let j=0;j<3;j++)eq(A[i][j]*3n**BigInt(ell+1),N**BigInt(ell+1)*BigInt(X[i][j])*d,"adj path grade");
  paths++;
  const W=G.map(g=>BigInt((3+g[0])**2)), wz=W.reduce((a,b)=>a+b,0n);
  const k=G.reduce((s,g,i)=>s+W[i]*BigInt(tr(R(g))),0n);
  eq(Z,N*wz**BigInt(ell),"tree Z");
  for(let i=0;i<3;i++)for(let j=0;j<3;j++)eq(B[i][j]*3n*(3n*wz)**BigInt(ell),Z*k**BigInt(ell)*BigInt(X[i][j])*d,"tree weighted");
  trees++;
  if(ell<3)continue;
  let Cn=0n;
  all(ell+1,g=>{let w=1n;for(let i=0;i<ell;i++)w*=BigInt((3+h(v[i],p[i],g[i],g[i+1]))**2);Cn+=w*BigInt(h(V[3],P[3],g[0],g[ell]))});
  // trial chord oriented x0 -> xell, not cycle closing reversed.
  const kf=G.reduce((s,g,i)=>s+W[i]*BigInt(g[0]),0n);
  const traceV=mul(V[3],inv(prod(v)))[0], traceP=mul(prod(p),inv(P[3]))[0];
  eq(Cn*4n*(2n*wz)**BigInt(ell),2n*Z*kf**BigInt(ell)*BigInt(traceV*traceP),"tree chord mean");
  chords++;
 }
}
console.log({ortho,loops,paths,trees,chords,proper});

