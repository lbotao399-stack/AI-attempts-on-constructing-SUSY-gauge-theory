
const Z=[0n,0n],O=[1n,0n],I=[0n,1n];
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],nz=a=>a[0]!==0n||a[1]!==0n;
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[0],-a[1]],sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],sc=(a,k)=>[a[0]*k,a[1]*k];
const mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
function div(a,b){if(!nz(a))return Z;if(b[1]===0n){if(a[0]%b[0]||a[1]%b[0])throw Error("nonexact real division");return [a[0]/b[0],a[1]/b[0]]}
const d=b[0]*b[0]+b[1]*b[1],n=mul(a,[b[0],-b[1]]);if(n[0]%d||n[1]%d)throw Error("nonexact complex division");return [n[0]/d,n[1]/d]}
const zero=n=>Array.from({length:n},()=>Array(n).fill(Z));
const mm=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,v,k)=>add(s,mul(v,B[k][j])),Z)));
const e4=zero(4);for(let i=0;i<4;i++)e4[i][i]=O;
const C=zero(4),G4=zero(4);
for(let i=0;i<2;i++){C[i][i+2]=O;C[i+2][i]=neg(O);G4[i][i]=O;G4[i+2][i+2]=neg(O)}
const gam=[e4,[[O,Z],[Z,O]],[[Z,I],[I,Z]],[[I,Z],[Z,neg(I)]]].slice(1).map(A=>{
 const g=zero(4);for(let i=0;i<2;i++)for(let j=0;j<2;j++){g[i][j+2]=A[i][j];g[j+2][i]=[A[i][j][0],-A[i][j][1]]}return g;
}).concat([G4]);
const kron=(A,B)=>A.flatMap(r=>B.map(s=>r.flatMap(v=>s.map(w=>sc(v,w)))));
const rot=([a,b,c,d])=>[
 [a*a+b*b-c*c-d*d,2n*(b*c-a*d),2n*(b*d+a*c)],
 [2n*(b*c+a*d),a*a-b*b+c*c-d*d,2n*(c*d-a*b)],
 [2n*(b*d-a*c),2n*(c*d+a*b),a*a-b*b-c*c+d*d]];
const tr=A=>A[0].map((_,i)=>A.map(r=>r[i]));
const Cmp=gam.map(g=>mm(C,e4.map((r,i)=>r.map((v,j)=>sub(v,g[i][j])))));
const Cpp=gam.map(g=>mm(C,e4.map((r,i)=>r.map((v,j)=>add(v,g[i][j])))));
const Nt=12,n=144,active=Array.from({length:6},(_,i)=>5*12+i).concat(Array.from({length:6},(_,i)=>6*12+6+i)),activeS=new Set(active);
const hard=Array.from({length:n},(_,i)=>i).filter(i=>!activeS.has(i));
const rs=[3,5,7],at=rs.map(r=>[(11-r)/2,(11+r)/2]);
const L=2n*4225n*2592n,Id3=[[1n,0n,0n],[0n,1n,0n],[0n,0n,1n]];
const qq=[[63n,16n,0n,0n],[63n,0n,16n,0n],[65n,0n,0n,0n]];
const A=zero(n+2*rs.length);
function put(t,s,mat,f){for(let i=0;i<12;i++)for(let j=0;j<12;j++){const r=t*12+i,c=s*12+j; A[r][c]=add(A[r][c],sc(mat[i][j],f))}}
for(let t=0;t<Nt;t++){
 put(t,t,kron(C,Id3),L*4n-L/2592n);
 for(let d=0;d<3;d++){
 const r=rot(t===5||t===6?qq[2]:qq[d]);
 put(t,t,kron(Cmp[d],r),-L/(2n*4225n));
 put(t,t,kron(Cpp[d],tr(r)),-L/(2n*4225n));
 }
 let s=(t+1)%Nt,sg=t===Nt-1?-1n:1n;
 if(t!==5){put(t,s,kron(Cmp[3],Id3),-L/2n*sg);put(s,t,kron(Cpp[3],Id3),-L/2n*sg)}
}
for(let j=0;j<at.length;j++){
 // F = color-3 curvature times upper spin at plus time; reflected transform is -lower spin.
 const u=at[j][1]*12+6+2,v=at[j][0]*12+2;
 A[u][n+2*j]=neg(O);A[n+2*j][u]=O;A[v][n+2*j+1]=O;A[n+2*j+1][v]=neg(O);
}
for(let i=0;i<A.length;i++)for(let j=0;j<A.length;j++)if(!eq(A[i][j],neg(A[j][i])))throw Error("matrix not skew");
const order=hard.concat(active,Array.from({length:2*rs.length},(_,i)=>n+i));
const M=order.map(i=>order.map(j=>A[i][j]));
let parity=0;for(let i=0;i<order.length;i++)for(let j=0;j<i;j++)if(order[j]>order[i])parity^=1;
function elim(B,st,en,d,allowSwaps,window){
 let par=0;
 for(let k=st;k<en;k+=2){
  let j=k+1;while(j<window&&!nz(B[k][j]))j++;
  if(j===window){if(allowSwaps)return [Z,par];throw Error("hard odd pivot");}
  if(j!==k+1){[B[k+1],B[j]]=[B[j],B[k+1]];for(let l=k;l<B.length;l++)[B[l][k+1],B[l][j]]=[B[l][j],B[l][k+1]];par^=1;}
  const p=B[k][k+1];
  for(let x=k+2;x<B.length;x++)for(let y=x+1;y<B.length;y++){
    let v=mul(p,B[x][y]);
    if(nz(B[k][x])&&nz(B[k+1][y]))v=sub(v,mul(B[k][x],B[k+1][y]));
    if(nz(B[k][y])&&nz(B[k+1][x]))v=add(v,mul(B[k][y],B[k+1][x]));
    B[x][y]=div(v,d);B[y][x]=neg(B[x][y]);
  }d=p;
 }
 return [d,par];
}
const hc=hard.length, [pivot,ps]=elim(M,0,hc,O,false,hc);
const small=M.slice(hc).map(r=>r.slice(hc));
function values(q){const r=rot(q),B=small.map(r=>r.slice());
 for(let i=0;i<6;i++)for(let j=0;j<6;j++){
  const x=i%3,y=j%3;if(Math.floor(i/3)!==Math.floor(j/3))continue;
  const d=sc(pivot,-L*r[x][y]);B[i][6+j]=add(B[i][6+j],d);B[6+j][i]=neg(B[i][6+j]);
 }
 const out=[];
 for(let i=-1;i<rs.length;i++){
  const ix=Array.from({length:12},(_,j)=>j);if(i>=0)ix.push(12+2*i,13+2*i);
  const N=ix.map(u=>ix.map(v=>B[u][v]));const [d,p]=elim(N,0,N.length,pivot,true,N.length);
  out.push((p^ps^parity)?neg(d):d);
 }
 return out;
}
const ref=values([1n,0n,0n,0n]);

const fact=[1n];for(let i=1;i<=12;i++)fact.push(fact[i-1]*BigInt(i));
const comb=(n,k)=>fact[n]/fact[k]/fact[n-k];
const sph=[1n];for(let k=1;k<=6;k++)sph.push(sph[k-1]*BigInt(2*k+2));
const odd=[1n];for(let k=1;k<=6;k++)odd.push(odd[k-1]*BigInt(2*k-1));
let fall=[[1n]];
for(let j=0;j<12;j++){const c=fall[j],d=Array(j+2).fill(0n);for(let k=0;k<c.length;k++){d[k]-=BigInt(j)*c[k];d[k+1]+=c[k]}fall.push(d)}
let grids=[],key=new Map;for(let a=0;a<=12;a++)for(let b=0;b<=12-a;b++)for(let c=0;c<=12-a-b;c++)for(let d=0;d<=12-a-b-c;d++){
 const x=[a,b,c,d];key.set(x.join(","),grids.length);grids.push(x);
}
let tensor=grids.map(x=>values(x.map(BigInt)));
for(let axis=0;axis<4;axis++)tensor=grids.map(x=>{
 const z=Array(4).fill(Z), y=x.slice();
 for(let j=0;j<=x[axis];j++){
  y[axis]=j;const w=comb(x[axis],j)*((x[axis]-j)%2?-1n:1n),u=tensor[key.get(y.join(","))];
  for(let k=0;k<4;k++)z[k]=add(z[k],sc(u[k],w));
 }return z;
});
const common=fact[12]*sph[6];
function weight(a){let s=0n;
 const f=a.reduce((n,j)=>n*fact[j],1n);
 for(let i=0;i<=a[0];i+=2)for(let j=0;j<=a[1];j+=2)for(let k=0;k<=a[2];k+=2)for(let l=0;l<=a[3];l+=2){
  const c=fall[a[0]][i]*fall[a[1]][j]*fall[a[2]][k]*fall[a[3]][l];
  if(c===0n)continue;
  s+=c*odd[i/2]*odd[j/2]*odd[k/2]*odd[l/2]*(common/(f*sph[(i+j+k+l)/2]));
 }
 return s;
}
const mean=Array(4).fill(Z);
for(let i=0;i<grids.length;i++){const w=weight(grids[i]);for(let k=0;k<4;k++)mean[k]=add(mean[k],sc(tensor[i][k],w))}
const abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a}
function rat(a,b){if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]}
function dec(a,b,d=20){const q=a<0n&&b>0n?"-":"";a=abs(a);b=abs(b);const x=a/b,y=((a%b)*10n**BigInt(d))/b;return q+x.toString()+"."+y.toString().padStart(d,"0")}
function pred(x){const res=Array(4).fill(Z);
 function bn(t,k){let q=1n;for(let i=0;i<k;i++)q*=t-BigInt(i);return q/fact[k]}
 for(let j=0;j<grids.length;j++){
  let w=1n;for(let h=0;h<4;h++)w*=bn(x[h],grids[j][h]);
  for(let k=0;k<4;k++)res[k]=add(res[k],sc(tensor[j][k],w));
 }return res;
}
for(const q of [[1n,-2n,3n,4n],[-1n,2n,-1n,-3n],[0n,0n,0n,0n],[-2n,4n,7n,-1n]]){
 const a=pred(q),b=values(q);for(let i=0;i<4;i++)if(!eq(a[i],b[i]))throw Error("polynomial replay mismatch");
}
const qm=([a,b,c,d],[x,y,z,w])=>[a*x-b*y-c*z-d*w,a*y+b*x+c*w-d*z,a*z-b*w+c*x+d*y,a*w+b*z-c*y+d*x];
const qd=([a,b,c,d])=>[a,-b,-c,-d];
const cm=(a,b)=>qm(qm(qm(a,b),qd(a)),qd(b));
const [q1,q2]=qq;
const Fs=[cm(q1,q2),cm(q2,qd(q1)),cm(qd(q1),qd(q2)),cm(qd(q2),q1)];
const f=[0,1,2,3].map(i=>Fs.reduce((u,v)=>u+v[i],0n));
if(f[1]||f[2])throw Error("clover color not extremal");
const fr=rat(f[3],4n*65n**4n);
if(mean.some(x=>x[1]))throw Error("nonreal Haar result");
console.log({grid:grids.length,f:fr.map(String),refDigits:ref[0][0].toString().length,
relativeRawDen:dec(mean[0][0],common*ref[0][0]),
covariance:mean.slice(1).map(v=>dec(v[0]*L*fr[0]**2n,mean[0][0]*fr[1]**2n)),
referenceCovariance:ref.slice(1).map(v=>dec(v[0]*L*fr[0]**2n,ref[0][0]*fr[1]**2n)),
exactRawIntegrated:mean.map(v=>rat(v[0],common).map(String))});

// Exact signed output stored separately in X3_NATIVE_SINGLE_CONDITIONAL_AP_HAAR.md.
