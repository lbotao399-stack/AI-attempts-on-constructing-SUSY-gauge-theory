const N=36,S=10n**48n,iv=(a,b=a)=>[a,b], cn=(a)=>iv(BigInt(a)*S),unit=iv(-1n,1n);
const fd=(a,b)=>{if(b<0n)return fd(-a,-b);let q=a/b;if(a%b<0n)q--;return q}, cd=(a,b)=>-fd(-a,b);
const min=a=>a.reduce((x,y)=>x<y?x:y),max=a=>a.reduce((x,y)=>x>y?x:y);
const lo=(a,b)=>iv(fd(a*S,b),cd(a*S,b)),add=(a,b)=>iv(a[0]+b[0],a[1]+b[1]),neg=a=>iv(-a[1],-a[0]),sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{let c=a.flatMap(x=>b.map(y=>x*y));return iv(fd(min(c),S),cd(max(c),S))};
const sc=(a,k)=>{k=BigInt(k);return k>=0n?iv(k*a[0],k*a[1]):iv(k*a[1],k*a[0])};
const ldiv=(a,k)=>iv(fd(a[0],BigInt(k)),cd(a[1],BigInt(k)));
const div=(a,b)=>{if(b[0]<=0n)throw Error('nonpositive physical Fourier denominator');let q=a.flatMap(x=>b.map(y=>lo(x,y)));return iv(min(q.map(x=>x[0])),max(q.map(x=>x[1])))};
function atan(q){let a=cn(0);for(let j=0;j<45;j++)a=add(a,lo((-1n)**BigInt(j),(2n*BigInt(j)+1n)*(BigInt(q)**BigInt(2*j+1))));return add(a,unit)}
const pi=sub(sc(atan(5),16),sc(atan(239),4));
function trigSeries(x,odd){let sum=odd?x:cn(1),u=sum,square=neg(mul(x,x));for(let k=1;k<=45;k++){let a=2*k+odd;u=ldiv(mul(u,square),a*(a-1));sum=add(sum,u)}return add(sum,unit)}
const sg=k=>k<0?-1:1;
function trig(n,odd){n=((n%(2*N))+2*N)%(2*N);let s=1;if(n>N){n=2*N-n;if(odd)s=-s;}if(n>N/2){n=N-n;if(!odd)s=-s;}return sc(trigSeries(ldiv(sc(pi,n),N),odd),s)}
const cs=Array.from({length:2*N},(_,i)=>trig(i,0)),sn=Array.from({length:2*N},(_,i)=>trig(i,1));
const Cs=k=>cs[((k%(2*N))+2*N)%(2*N)],Sn=k=>sn[((k%(2*N))+2*N)%(2*N)];
const nodes=Array.from({length:N/2+1},(_,i)=>[sub(cn(1),Cs(2*i)),mul(Sn(2*i),Sn(2*i)),i===0||i===N/2?1:2]);
let AB=new Map();for(const n of [0,1,12,13])AB.set(n,[cn(0),cn(0)]);
for(let i=0;i<nodes.length;i++)for(let j=i;j<nodes.length;j++)for(let k=j;k<nodes.length;k++){
 const [a,b]=[0,1].map(s=>add(add(nodes[i][s],nodes[j][s]),nodes[k][s]));
 const wt=nodes[i][2]*nodes[j][2]*nodes[k][2]*(i===k?1:i===j||j===k?3:6);
 for(let f=1;f<2*N;f+=2){
 const aa=sub(add(a,sub(cn(1),Cs(f))),lo(1n,2n)); const b0=Sn(f);
 const dd=add(add(mul(aa,aa),mul(b0,b0)),b);
 const X=div(aa,dd),Y=div(b0,dd);
 for(const d of AB.keys()){const z=AB.get(d);z[0]=add(z[0],sc(mul(X,Cs(d*f)),wt));z[1]=add(z[1],sc(mul(Y,Sn(d*f)),wt));}
 }
}
for(const vals of AB.values()) for(let i=0;i<vals.length;i++)vals[i]=ldiv(vals[i],N**4);
const eye=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>i===j?1:0));
const g0=[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]], C=[[0,1,0,0],[-1,0,0,0],[0,0,0,-1],[0,0,1,0]];
const map=(n,m,f)=>Array.from({length:n},(_,i)=>Array.from({length:m},(_,j)=>f(i,j))), U=A=>A.map(r=>r.map(cn)), mm=(A,B)=>map(A.length,B[0].length,(i,j)=>A[0].reduce((z,a,k)=>add(z,mul(A[i][k],B[k][j])),cn(0))), ma=(A,B)=>map(A.length,A[0].length,(i,j)=>add(A[i][j],B[i][j])), msc=(A,k)=>A.map(r=>r.map(a=>sc(a,k))),tr=A=>A.reduce((z,a,i)=>add(z,a[i]),cn(0));
function invBlock(d){let s=1;while(d>N/2){d-=N;s=-s}while(d<-N/2){d+=N;s=-s}const [a,b]=AB.get(Math.abs(d));return msc(mm(map(4,4,(i,j)=>add(sc(a,eye[i][j]),sc(b,g0[i][j]*sg(d)))),U(C)),-s);}
const end=[0,35],blocks=map(2,2,(i,j)=>invBlock(end[i]-end[j])),Q=map(8,8,(i,j)=>blocks[i>>2][j>>2][i%4][j%4]);
const row=map(1,8,(i,j)=>invBlock(12-end[j>>2])[0][j%4]),col=map(8,1,(i,j)=>invBlock(end[i>>2])[i%4][1]);
const g=invBlock(12)[0][1];
const fw=mm(U(C),map(4,4,(i,j)=>lo(BigInt(eye[i][j]-g0[i][j]),2n)));
const rv=mm(U(C),map(4,4,(i,j)=>lo(BigInt(eye[i][j]+g0[i][j]),2n)));
const H=(s)=>map(8,8,(i,j)=>(i>>2)===(j>>2)?cn(0):(i<4?sc(rv[i][j-4],s):fw[i-4][j]));
const Hp=H(1),Hm=H(-1),K=mm(Q,Hm);
const lapVac=sc(sub(tr(mm(Q,Hp)),tr(mm(K,K))),-12);
const lapPin=sc(mm(mm(row,ma(Hp,msc(mm(mm(Hm,Q),Hm),-2))),col)[0][0],8);
const raw=add(lapPin,mul(g,lapVac));
for(const [k,v] of Object.entries({flat_pin:g,vacuum_lap:lapVac,divided_pin_lap:lapPin,raw_cofactor_lap:raw}))console.log(k,v.map(x=>String(x)),v.map(x=>Number(x)/Number(S)));

// Independent rank-one AP spin-sector formulas.
const ABspin=(d,eps)=>{let s=1;while(d>N/2){d-=N;s=-s}while(d<-N/2){d+=N;s=-s}let [a,b]=AB.get(Math.abs(d));return sc(add(a,sc(b,eps*sg(d))),s);};
const alpha=ABspin(-35,-1),revAlpha=ABspin(35,1);
const mu=mul(alpha,sub(cn(1),alpha));
const uMinus=mul(ABspin(12-35,-1),ABspin(0,-1));const uPlus=mul(ABspin(12,1),ABspin(35,1));
const ct=mul(add(uPlus,uMinus),sub(cn(1),sc(alpha,2)));
const c=mul(lo(2n,3n),ct);
const ztheta=lo(1n,5n), F=sub(cn(1),sc(mul(mu,ztheta),4));
const vacOld=mul(F,F), cofOld=sub(mul(g,vacOld),mul(mul(ct,ztheta),F));
const overlap=(a,b)=>a[0]<=b[1]&&b[0]<=a[1];
if(!overlap(alpha,revAlpha)||!overlap(lapVac,sc(mu,-48))||!overlap(lapPin,sc(c,-6)))throw Error("rank-one orientation mismatch");
if(!(g[0]>0n&&mu[0]>0n&&sc(mu,8)[1]<S&&c[0]>0n))throw Error("radial monotonicity inconclusive");
const archived=(a,b)=>iv(BigInt(a)*10n**8n,BigInt(b)*10n**8n);
if(!overlap(vacOld,archived('9515099667159023352155076631563701031955','9515099667159023352155076631563701570261'))||!overlap(cofOld,archived('4589010878771257289490238758926735','4589010878771257289490238758926843')))throw Error("archived outward mismatch");
for(const [k,v] of Object.entries({alpha,mu,c,vacOld,cofOld}))console.log(k,v.map(x=>String(x)),v.map(x=>Number(x)/Number(S)));

// Full finite-stiffness conditional integration at kappa=24 log 36.
const zlog=lo(5n,7n); let atanh=cn(0),zpow=zlog;
for(let j=0;j<300;j++){atanh=add(atanh,ldiv(zpow,2*j+1));zpow=mul(zpow,mul(zlog,zlog));}
const kappa=sc(add(atanh,iv(0n,1n)),96);
if(!(kappa[0]>cn(85)[1]&&kappa[1]<cn(87)[0]))throw Error("stiffness bound");
const Hmom=[cn(1)];for(let j=1;j<=205;j++)Hmom.push(ldiv(sc(Hmom[j-1],2*j-1),2*j+2));
let mom=Array.from({length:8},()=>cn(0)),taylor=cn(1);
for(let j=0;j<=400;j++){
 for(let k=0;k<mom.length;k++)if((j+k)%2===0)mom[k]=add(mom[k],mul(taylor,Hmom[(j+k)/2]));
 taylor=ldiv(mul(taylor,kappa),j+1);
}
const tail=sc(taylor,2)[1];mom=mom.map(q=>add(q,iv(0n,tail)));
const mean=mom.map(q=>div(q,mom[0]));
const zf=[cn(1),sc(mu,-8),sc(mul(mu,mu),16)];
const zr=[g,sub(sc(mul(g,mu),-8),c),add(sc(mul(g,mul(mu,mu)),16),sc(mul(c,mu),4))];
// polynomial in y=1-x^2
function reading(p,k){const binom=[[1],[1,1],[1,2,1]];return p.reduce((sum,v,i)=>add(sum,mul(v,binom[i].reduce((z,b,j)=>add(z,sc(mean[k+2*j],(-1)**j*b)),cn(0)))),cn(0));}
const v0=reading(zf,0),r0=reading(zr,0),dv=sub(reading(zf,1),mul(v0,mean[1])),dr=sub(reading(zr,1),mul(r0,mean[1]));
const dRatio=div(sub(mul(dr,v0),mul(r0,dv)),mul(v0,v0));
if(!(dv[0]>0n&&dr[0]>0n&&dRatio[0]>0n))throw Error("finite stiffness sign");
for(const [k,v] of Object.entries({kappa,v0,r0,dv,dr,dRatio}))console.log(k,v.map(x=>String(x)),v.map(x=>Number(x)/Number(S)));


const dipK=sub(uMinus,uPlus);
const fbar=[cn(1),sc(mu,-4)];
const dipMom=sub(sub(mean[1],mean[3]),sc(mul(mu,add(sub(mean[1],sc(mean[3],2)),mean[5])),4));
const rawDip=ldiv(mul(dipK,dipMom),3),divDip=div(rawDip,v0);
const y2F=sub(add(sub(cn(1),sc(mean[2],2)),mean[4]),sc(mul(mu,sub(add(sub(cn(1),sc(mean[2],3)),sc(mean[4],3)),mean[6])),4));
const quad=ldiv(mul(ct,y2F),15), qDiv=div(quad,v0);
for(const [k,v] of Object.entries({dipK,dipMom,rawDip,divDip,quad,qDiv,y2F}))console.log(k,v.map(x=>String(x)),v.map(x=>Number(x)/Number(S)));

if(!(dipK[0]>0n&&rawDip[0]>0n&&quad[0]>0n))throw Error("transverse moments do not certify strict signs");
// Independent full selected 24-row real adjoint update for the archived rotation.
const R= [[lo(3n,5n),lo(-4n,5n),cn(0)],[lo(4n,5n),lo(3n,5n),cn(0)],[cn(0),cn(0),cn(1)]];
const W=map(24,24,(i,j)=>{
 const ii=Math.floor(i/3),jj=Math.floor(j/3),a=i%3,b=j%3;
 if((ii>>2)===(jj>>2))return cn(0);
 return mul(ii<4?rv[ii][jj-4]:fw[ii-4][jj],sub(ii<4?R[b][a]:R[a][b],cn(a===b?1:0)));
});
const Q24=map(24,24,(i,j)=>i%3===j%3?Q[Math.floor(i/3)][Math.floor(j/3)]:cn(0));
const L=map(1,24,(i,j)=>j%3===1?row[0][Math.floor(j/3)]:cn(0));
const xCol=map(24,1,(i,j)=>i%3===0?col[Math.floor(i/3)][0]:cn(0));
const Bsys=ma(map(24,24,(i,j)=>cn(i===j?1:0)),mm(Q24,W));
function signedDivide(a,b){return b[1]<0n?div(neg(a),neg(b)):div(a,b);}
function solveEnclose(A,B){
 const n=A.length,X=A.map((r,i)=>[...r,B[i][0]]);
 let prod=cn(1);
 for(let k=0;k<n;k++){
  let p=k;while(p<n&&X[p][k][0]<=0n&&X[p][k][1]>=0n)p++;
  if(p===n)throw Error("selected update uncertain pivot");
  if(p!==k){[X[p],X[k]]=[X[k],X[p]];prod=neg(prod);}
  prod=mul(prod,X[k][k]);
  for(let i=k+1;i<n;i++){const q=signedDivide(X[i][k],X[k][k]);for(let j=k+1;j<=n;j++)X[i][j]=sub(X[i][j],mul(q,X[k][j]));}
 }
 const x=Array(n);
 for(let i=n-1;i>=0;i--){let v=X[i][n];for(let j=i+1;j<n;j++)v=sub(v,mul(X[i][j],x[j]));x[i]=signedDivide(v,X[i][i]);}
 return [x.map(v=>[v]),prod];
}
const [sol,detSelected]=solveEnclose(Bsys,xCol);
const dividedOff=neg(mm(mm(L,W),sol)[0][0]);
const archivedOff=mul(dividedOff,vacOld);
const predictedOff=mul(lo(2n,5n),mul(dipK,F));
if(!overlap(detSelected,mul(vacOld,vacOld))||!overlap(archivedOff,predictedOff)||archivedOff[0]<=0n)throw Error("direct real offdiagonal orientation mismatch");
for(const [k,v] of Object.entries({archivedOff,predictedOff}))console.log(k,v.map(x=>String(x)),v.map(x=>Number(x)/Number(S)));

const momAdj=sub(sub(mean[2],mean[4]),sc(mul(mu,add(sub(mean[2],sc(mean[4],2)),mean[6])),4));
const rawAdj=ldiv(mul(dipK,momAdj),3),divAdj=div(rawAdj,v0);
if(rawAdj[0]<=0n)throw Error("adjoint center-even response");
for(const [k,v] of Object.entries({rawAdj,divAdj}))console.log(k,v.map(x=>String(x)),v.map(x=>Number(x)/Number(S)));


const eXAdj=sub(sub(mean[3],mean[5]),sc(mul(mu,add(sub(mean[3],sc(mean[5],2)),mean[7])),4));
const dRaw=ldiv(mul(dipK,sub(eXAdj,mul(momAdj,mean[1]))),3);
const dDiv=div(sub(mul(dRaw,v0),mul(rawAdj,dv)),mul(v0,v0));
if(dRaw[1]>=0n||dDiv[1]>=0n)throw Error('center-even scalar stiffness derivative not negative');
for(const [k,v] of Object.entries({dRaw,dDiv}))console.log(k,v.map(x=>String(x)),v.map(x=>Number(x)/Number(S)));
