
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
const Nt=12,n=144,active=[2,8].flatMap(t=>Array.from({length:6},(_,i)=>t*12+i).concat(Array.from({length:6},(_,i)=>(t+1)*12+6+i))),activeS=new Set(active);
const hard=Array.from({length:n},(_,i)=>i).filter(i=>!activeS.has(i));
const rs=[3,9],at=rs.map(r=>[(11-r)/2,(11+r)/2]);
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
 if(t!==2&&t!==8){put(t,s,kron(Cmp[3],Id3),-L/2n*sg);put(s,t,kron(Cpp[3],Id3),-L/2n*sg)}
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
function values(qs,ds){const B=small.map(r=>r.slice());for(let jh=0;jh<2;jh++){const r=rot(qs[jh]),dd=ds[jh],o=12*jh;
 for(let i=0;i<6;i++)for(let j=0;j<6;j++){
  const x=i%3,y=j%3;if(Math.floor(i/3)!==Math.floor(j/3))continue;
  const d=sc(pivot,-L*r[x][y]/dd);B[o+i][o+6+j]=add(B[o+i][o+6+j],d);B[o+6+j][o+i]=neg(B[o+i][o+6+j]);
 }
 }const out=[];
 for(let i=-1;i<rs.length;i++){
  const ix=Array.from({length:24},(_,j)=>j);if(i>=0)ix.push(24+2*i,25+2*i);
  const N=ix.map(u=>ix.map(v=>B[u][v]));const [d,p]=elim(N,0,N.length,pivot,true,N.length);
  out.push((p^ps^parity)?neg(d):d);
 }
 return out;
}
const ref=values([[1n,0n,0n,0n],[1n,0n,0n,0n]],[1n,1n]);

const S=10n**55n,zeroI=[0n,0n],oneI=[S,S];
const floor=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b);
const ceil=(a,b)=>-floor(-a,b);
const ri=(a,b=1n)=>[floor(a*S,b),ceil(a*S,b)];
const plus=(a,b)=>[a[0]+b[0],a[1]+b[1]],minus=(a,b)=>[a[0]-b[1],a[1]-b[0]];
function times(a,b){const p=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];let lo=p[0],hi=p[0];for(const t of p){if(t<lo)lo=t;if(t>hi)hi=t}return [floor(lo,S),ceil(hi,S)]}
const scale=(a,b,c=1n)=>times(a,ri(b,c));
function ratio(a,b){if(b[0]<=0n)throw Error("possibly nonpositive denominator");return times(a,[floor(S*S,b[1]),ceil(S*S,b[0])]);}
const fa=[1n],odd=[1n];for(let i=1;i<=90;i++){fa.push(fa[i-1]*BigInt(i));odd.push(odd[i-1]*BigInt(2*i-1));}
function logA(d){let z=zeroI;for(let k=0;k<64;k++)z=plus(z,ri(2n,BigInt(2*k+1)*d**BigInt(2*k+1)));
 const t=ri(2n*d*d,129n*d**129n*(d*d-1n));return [z[0],z[1]+t[1]]}
const lg=plus(scale(logA(3n),3n),logA(5n));
const lambda=scale(lg,8n*256n,4225n);
if(lambda[1]>=2n*S)throw Error("bad lambda upper");
const K0=36,pl=[oneI];for(let i=1;i<=K0;i++)pl.push(times(pl[i-1],lambda));
const baseTail=ri(4n**37n*38n,fa[37]*34n);
const mu=Array.from({length:4},()=>Array(4).fill(zeroI)), mut=Array.from({length:4},()=>Array(4).fill(zeroI));
for(let a=0;a<=K0;a++)for(let b=0;b<=K0-a;b++)for(let c=0;c<=K0-a-b;c++){
 const k=a+b+c, coeff=scale(pl[k],2n**BigInt(a),fa[a]*fa[b]*fa[c]);
 for(let i=0;i<4;i++)for(let j=i;j<4;j++){
  const v=[a,b,c,0];v[i]++;v[j]++;
  const num=v.reduce((z,l)=>z*odd[l],1n),den=2n**BigInt(k+2)*fa[k+3];
  const term=scale(coeff,num,den);mu[i][j]=plus(mu[i][j],term);mut[i][j]=plus(mut[i][j],scale(term,BigInt(2*v[1]+2*v[2]+4*v[3]+4),BigInt(2*(k+4))));
 }
}
for(let i=0;i<4;i++)for(let j=i;j<4;j++){const t=scale(baseTail,1n,i===j?8n:24n);mu[i][j]=[mu[i][j][0],mu[i][j][1]+t[1]];mu[j][i]=mu[i][j];mut[i][j]=[mut[i][j][0],mut[i][j][1]+2n*t[1]];mut[j][i]=mut[i][j];}
const orbit=[],w=[],wt=[];
for(let i=0;i<4;i++){
 const q=[0n,0n,0n,0n];q[i]=1n;orbit.push([[q,1n]]);
 let e=mu[i][i];for(let j=0;j<4;j++)if(j!==i)e=minus(e,mu[i][j]);w.push(e);let et=mut[i][i];for(let j=0;j<4;j++)if(j!==i)et=minus(et,mut[i][j]);wt.push(et);
}
for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
 const a=[0n,0n,0n,0n],b=a.slice();a[i]=a[j]=b[i]=1n;b[j]=-1n;
 orbit.push([[a,2n],[b,2n]]);w.push(scale(mu[i][j],4n));wt.push(scale(mut[i][j],4n));
}
const raw=Array(3).fill(zeroI), extra=Array(3).fill(zeroI);let evaluations=0;
for(let i=0;i<orbit.length;i++)for(let j=0;j<orbit.length;j++){
 const t=times(w[i],w[j]),factor=ref[0][0]*BigInt(orbit[i].length*orbit[j].length),u=Array(3).fill(Z);
 for(const [q,d] of orbit[i])for(const [r,e] of orbit[j]){
  const v=values([q,r],[d,e]);for(let k=0;k<3;k++)u[k]=add(u[k],v[k]);evaluations++;
 }
 const v0=ri(u[0][0],factor);extra[0]=plus(extra[0],times(v0,times(wt[i],w[j])));extra[1]=plus(extra[1],times(v0,times(w[i],wt[j])));extra[2]=plus(extra[2],times(v0,times(wt[i],wt[j])));
 for(let k=0;k<3;k++){if(u[k][1])throw Error("imag orbit");raw[k]=plus(raw[k],times(t,ri(u[k][0],factor)));}
}
function expPos(x){let q=oneI,z=q;for(let n=1;n<=80;n++){q=scale(times(q,x),1n,BigInt(n));z=plus(z,q);}
 const xmax=ceil(x[1],S);const t=ri(xmax**81n*82n,fa[81]*(82n-xmax));return [z[0],z[1]+t[1]]}
const exp4=expPos(scale(lambda,4n));
const den=ratio(raw[0],exp4);
const fnum=2032128n,fden=17850625n;
const cov=raw.slice(1).map(r=>scale(ratio(r,raw[0]),L*fnum*fnum,fden*fden));
const rawTilted=raw.map(r=>ratio(r,exp4));
function dec(x,d=24){let k=10n**BigInt(55-d);let a=floor(x[0],k),b=ceil(x[1],k);function fmt(q){const sign=q<0n?"-":"";q=q<0n?-q:q;const u=q.toString().padStart(d+1,"0");return sign+u.slice(0,-d)+"."+u.slice(-d);}
return [fmt(a),fmt(b)];}
const expect=extra.map(x=>ratio(x,raw[0])),pcov=minus(expect[2],times(expect[0],expect[1]));const actionCov=scale(pcov,512n**2n,4225n**2n);
console.log({plaquetteT:expect.map(x=>dec(x)),plaquetteTcov:dec(pcov),actionCov:dec(actionCov),evaluations,lambda:dec(lambda),den:dec(den),cov:cov.map(z=>dec(z)),rawTilted:rawTilted.map(z=>z.map(String)),referencePf:ref[0][0].toString(),relativeRawNumerators:rawTilted.slice(1).map(z=>dec(z)),refCov:ref.slice(1).map(v=>dec(ri(v[0]*L*fnum*fnum,ref[0][0]*fden*fden)))});

// Full interval and physical covariance certificate in X3_NATIVE_TWO_LINK_WILSON_AP_HAAR.md.
