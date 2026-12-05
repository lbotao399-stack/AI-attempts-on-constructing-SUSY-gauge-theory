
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
const Nt=10,n=120,active=[2,7].flatMap(t=>Array.from({length:12},(_,i)=>12*t+i)),activeS=new Set(active);
const hard=Array.from({length:n},(_,i)=>i).filter(i=>!activeS.has(i));
const rs=[5,1],at=[[2,7],[4,5]];
const L=2n*4225n*2592n*75n,Id3=[[1n,0n,0n],[0n,1n,0n],[0n,0n,1n]];
const qq=[[63n,16n,0n,0n],[63n,0n,16n,0n],[65n,0n,0n,0n]];
const A=zero(n+10);
function put(t,s,mat,f){for(let i=0;i<12;i++)for(let j=0;j<12;j++){const r=t*12+i,c=s*12+j; A[r][c]=add(A[r][c],sc(mat[i][j],f))}}
for(let t=0;t<Nt;t++){
 put(t,t,kron(C,Id3),L*4n-L/2592n);
 for(let d=0;d<3;d++){
 if(d===0&&(t===2||t===7)) continue; const ui=(t===1||t===8)?[63n,-16n,0n,0n]:(t>=3&&t<=6)?qq[0]:qq[2];const r=rot(d===0?ui:d===1?qq[1]:qq[2]);
 put(t,t,kron(Cmp[d],r),-L/(2n*4225n));
 put(t,t,kron(Cpp[d],tr(r)),-L/(2n*4225n));
 }
 let s=(t+1)%Nt,sg=t===Nt-1?-1n:1n;
 {put(t,s,kron(Cmp[3],Id3),-L/2n*sg);put(s,t,kron(Cpp[3],Id3),-L/2n*sg)}
}
const ffix=2032128n*300n;const ur=5*12+8,vr=4*12+2;
A[ur][n+2]=[-ffix,0n];A[n+2][ur]=[ffix,0n];A[vr][n+3]=[ffix,0n];A[n+3][vr]=[-ffix,0n];
for(let a=0;a<3;a++){const ur=5*12+6+a,vr=4*12+a;A[ur][n+4+a]=neg(O);A[n+4+a][ur]=O;A[vr][n+7+a]=O;A[n+7+a][vr]=neg(O);}
for(let i=0;i<A.length;i++)for(let j=0;j<A.length;j++)if(!eq(A[i][j],neg(A[j][i])))throw Error("matrix not skew");
const order=hard.concat(active,Array.from({length:10},(_,i)=>n+i));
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

const qm=([a,b,c,d],[x,y,z,w])=>[a*x-b*y-c*z-d*w,a*y+b*x+c*w-d*z,a*z-b*w+c*x+d*y,a*w+b*z-c*y+d*x];
const qd=([a,b,c,d])=>[a,-b,-c,-d],cm=(a,b)=>qm(qm(qm(a,b),qd(a)),qd(b));
const sf=4n*75n*4225n*4225n;
function vals(qs,ds){
 const B=small.map(r=>r.slice());const fs=[[],[]];
 for(let p=0;p<2;p++){
  const r=rot(qs[p]),rd=tr(r),w=kron(Cmp[0],r),z=kron(Cpp[0],rd),o=12*p;
  if(L%(2n*ds[p]))throw Error("scaling");
  for(let i=0;i<12;i++)for(let j=i+1;j<12;j++){
   const x=sc(add(w[i][j],z[i][j]),-L/(2n*ds[p]));
   B[o+i][o+j]=add(B[o+i][o+j],mul(pivot,x));B[o+j][o+i]=neg(B[o+i][o+j])
  }
  const q=qs[p],a=qq[1],F=[cm(q,a),cm(a,qd(q)),cm(qd(q),qd(a)),cm(qd(a),q)];
  for(let c=0;c<3;c++){
   const f=F.reduce((z,v)=>z+v[c+1],0n)*75n*4225n/ds[p];
   fs[p].push(f);const row=o+(p===1?6:0)+c,col=24+(1-p);
   B[row][col]=add(B[row][col],sc(pivot,p===1?-f:f));B[col][row]=neg(B[row][col]);
  }
 }
 const seed=Array.from({length:24},(_,i)=>i);
 const bw=B.map(r=>r.slice());const [pd,pr]=elim(bw,0,24,pivot,true,24);
 const good=nz(pd), orient=(p,v)=>(p^ps^parity)?neg(v):v;
 const get=(i,j)=>{
  if(good)return orient(pr,bw[i][j]);
  const ix=seed.concat([i,j]),N=ix.map(x=>ix.map(y=>B[x][y]));
  const [v,p]=elim(N,0,N.length,pivot,true,N.length);return orient(p,v);
 };
 const out=[orient(pr,pd)],left=[[[25,1n]],[[27,1n]],fs[0].map((v,a)=>[31+a,v])],
  right=[[[24,1n]],[[26,1n]],fs[1].map((v,a)=>[28+a,v])];
 for(let i=0;i<3;i++)for(let j=0;j<3;j++){
  let a=Z;for(const [x,u] of right[j])for(const [y,v] of left[i])if(u&&v)a=add(a,sc(get(x,y),u*v));
  out.push(a);
 }
 return out;
}
const ref=vals([[1n,0n,0n,0n],[1n,0n,0n,0n]],[1n,1n]);


const S=10n**55n,zeroI=[0n,0n],oneI=[S,S];
const floor=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b);
const ceil=(a,b)=>-floor(-a,b);
const ri=(a,b=1n)=>[floor(a*S,b),ceil(a*S,b)];
const plus=(a,b)=>[a[0]+b[0],a[1]+b[1]],minus=(a,b)=>[a[0]-b[1],a[1]-b[0]];
function times(a,b){const p=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];let lo=p[0],hi=p[0];for(const t of p){if(t<lo)lo=t;if(t>hi)hi=t}return [floor(lo,S),ceil(hi,S)]}
const scale=(a,b,c=1n)=>times(a,ri(b,c));
function ratio(a,b){if(b[0]<=0n)throw Error("possibly nonpositive denominator");return times(a,[floor(S*S,b[1]),ceil(S*S,b[0])]);}

const fa=[1n],odd=[1n],P2=[1n];for(let j=1;j<=180;j++){fa.push(fa[j-1]*BigInt(j));odd.push(odd[j-1]*BigInt(2*j-1));P2.push(2n*P2[j-1]);}
function logA(d){let z=zeroI;for(let k=0;k<64;k++)z=plus(z,ri(2n,BigInt(2*k+1)*d**BigInt(2*k+1)));const t=ri(2n*d*d,129n*d**129n*(d*d-1n));return [z[0],z[1]+t[1]]}
function atan(d){let z=zeroI;for(let k=0;k<60;k++)z=plus(z,ri(k%2?-1n:1n,BigInt(2*k+1)*d**BigInt(2*k+1)));return [z[0],z[1]+ri(1n,121n*d**121n)[1]]}
const pi=minus(scale(atan(5n),16n),scale(atan(239n),4n));
const lg=plus(scale(logA(3n),3n),logA(9n));const z1=scale(lg,504n,65n),z2=scale(lg,2048n,4225n);
if(z1[1]>=19n*S||z2[1]>=2n*S)throw Error("bad exponential upper");
const K1=96,K2=40;
const t1=ri(19n**97n*98n,fa[97]*79n),t2=ri(2n**41n*42n,fa[41]*40n);
const err=plus(scale(t1,9n),scale(t2,3n**19n));
const pow1=[oneI],pow2=[oneI];
for(let j=1;j<=K1;j++)pow1.push(scale(times(pow1[j-1],z1),1n,BigInt(j)));
for(let j=1;j<=K2;j++)pow2.push(times(pow2[j-1],z2));
const mono=[];for(let i=0;i<=3;i++)for(let j=0;j<=3-i;j++)for(let k=0;k<=3-i-j;k++)mono.push([i,j,k,3-i-j-k]);

function isqrt(n){let lo=0n,hi=2n*S;while(hi-lo>1n){const m=(hi+lo)/2n;if(m*m<=n)lo=m;else hi=m;}return lo;}
const r3=isqrt(3n*S*S),cos=scale([r3,r3+1n],1n,2n),sin=ri(1n,2n),twopi=ratio(ri(2n),pi);
const sn=[oneI],cs=[oneI];for(let j=1;j<=107;j++){sn.push(times(sn[j-1],sin));cs.push(times(cs[j-1],cos));}
const J=Array.from({length:103},()=>Array(46).fill(zeroI));
J[0][0]=scale(pi,1n,6n);
for(let v=1;v<=45;v++)J[0][v]=minus(scale(J[0][v-1],BigInt(2*v-1),BigInt(2*v)),scale(times(sn[2*v-1],cos),1n,BigInt(2*v)));
for(let v=0;v<=45;v++)J[1][v]=scale(sn[2*v+1],1n,BigInt(2*v+1));
for(let u=2;u<=102;u++)for(let v=0;v<=45;v++)J[u][v]=scale(plus(scale(J[u-2][v],BigInt(u-1)),times(sn[2*v+1],cs[u-1])),1n,BigInt(u+2*v));
const pimu=mono.map(()=>[zeroI,zeroI]);
for(let j=0;j<=K1;j++)for(let b=0;b<=K2;b++)for(let c=0;c<=K2-b;c++){
 const coeff=scale(times(pow1[j],pow2[b+c]),((b+c)%2?-1n:1n),fa[b]*fa[c]);
 for(let l=0;l<mono.length;l++){
  const m=mono[l],v=[m[0]+Math.floor(j/2),m[1]+b,m[2],m[3]+c],N=v.reduce((u,x)=>u+x,0),d=v[1]+v[2]+v[3];
  const cap=times(twopi,scale(J[2*m[0]+j][d+1],odd[v[1]]*odd[v[2]]*odd[v[3]],odd[d+1]));
  const all=j%2===0?ri(v.reduce((u,x)=>u*odd[x],1n),P2[N]*fa[N+1]):zeroI;
  pimu[l][0]=plus(pimu[l][0],times(coeff,cap));
  pimu[l][1]=plus(pimu[l][1],times(coeff,minus(all,cap)));
 }
}
for(let l=0;l<mono.length;l++)for(let h=0;h<2;h++)pimu[l][h]=plus(pimu[l][h],[-err[1],err[1]]);
const o=[],sides=[[],[]],axes=[],edges=[],faces=[];
function mom(idx,h){const a=[0,0,0,0];for(const i of idx)a[i]++;const l=mono.findIndex(b=>b.every((u,i)=>u===a[i]));if(l<0)throw Error("missing monomial");return pimu[l][h];}
for(let i=0;i<4;i++){
 const x=[0n,0n,0n,0n];x[i]=1n;axes.push(o.length);o.push([[x,1n]]);
}
for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
 const n=o.length, a=[0n,0n,0n,0n],b=a.slice(),c=a.slice(),d=a.slice();a[i]=b[i]=3n;a[j]=4n;b[j]=-4n;c[i]=d[i]=4n;c[j]=3n;d[j]=-3n;
 o.push([[a,25n],[b,25n]],[[c,25n],[d,25n]]);
 edges.push([i,j,n]);
}
for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(let k=j+1;k<4;k++){
 const n=o.length,nodes=[];for(let a of [-1n,1n])for(let b of [-1n,1n]){const v=[0n,0n,0n,0n];v[i]=1n;v[j]=a;v[k]=b;nodes.push([v,3n]);}o.push(nodes);faces.push([i,j,k,n]);
}
for(let h=0;h<2;h++){
 const w=Array(o.length).fill(zeroI);
 for(let i=0;i<4;i++)w[axes[i]]=mom([i,i,i],h);
 let e1=edges.map(([i,j])=>mom([i,i,j],h)),e2=edges.map(([i,j])=>mom([i,j,j],h));
 for(const [i,j,k,n] of faces){
  const t=mom([i,j,k],h);w[n]=scale(t,27n);
  for(const a of [i,j,k])w[axes[a]]=minus(w[axes[a]],t);
  for(let a=0;a<edges.length;a++){const [u,v]=edges[a];if([i,j,k].includes(u)&&[i,j,k].includes(v)){e1[a]=minus(e1[a],t);e2[a]=minus(e2[a],t);}}
 }
 for(let a=0;a<edges.length;a++){
  const [i,j,n]=edges[a];
  // det inverse for rs[[r,s],[s,r]] with r=9/25 and s=16/25.
  const A=scale(minus(scale(e1[a],9n),scale(e2[a],16n)),-625n,1008n);
  const B=scale(minus(scale(e2[a],9n),scale(e1[a],16n)),-625n,1008n);
  w[n]=A;w[n+1]=B;
  w[axes[i]]=minus(w[axes[i]],plus(scale(A,729n,15625n),scale(B,4096n,15625n)));
  w[axes[j]]=minus(w[axes[j]],plus(scale(A,4096n,15625n),scale(B,729n,15625n)));
 }
 sides[h]=w;
}
const raw=Array.from({length:2},()=>Array.from({length:2},()=>Array(10).fill(zeroI)));
let ev=0;
for(let a=0;a<o.length;a++)for(let b=0;b<o.length;b++){
 const u=Array(10).fill(Z);for(const [x,xd] of o[a])for(const [y,yd] of o[b]){
  const v=vals([x,y],[xd,yd]);for(let k=0;k<10;k++)u[k]=add(u[k],v[k]);ev++;
 }
 const p=ref[0][0]*BigInt(o[a].length*o[b].length);
 for(let i=0;i<2;i++)for(let j=0;j<2;j++){
  const w=times(sides[i][a],sides[j][b]);
  for(let k=0;k<10;k++){if(u[k][1])throw Error("imaginary projected orbit");raw[i][j][k]=plus(raw[i][j][k],times(w,ri(u[k][0],p)));}
 }
}
let rawDen=zeroI;const rawMark=Array(9).fill(zeroI);
for(let i=0;i<2;i++)for(let j=0;j<2;j++){rawDen=plus(rawDen,raw[i][j][0]);for(let k=0;k<9;k++)rawMark[k]=plus(rawMark[k],raw[i][j][k+1]);}
const factor=10n**16n;
function dec(x,d=24){let k=10n**BigInt(55-d);let a=floor(x[0],k),b=ceil(x[1],k);function fmt(q){const sign=q<0n?"-":"";q=q<0n?-q:q;const u=q.toString().padStart(d+1,"0");return sign+u.slice(0,-d)+"."+u.slice(-d);}
return [fmt(a),fmt(b)];}
const cc=r=>dec(scale(ratio(r,rawDen),L,sf*sf));
console.log({nodes:o.length,ev,den:dec(scale(rawDen,1n,factor)),
joint:raw.map(r=>r.map(u=>dec(ratio(u[0],rawDen)))),
rawMark:raw.map(r=>r.map(u=>u.slice(1).map(v=>dec(scale(v,1n,factor))))),
blocks:Array.from({length:9},(_,k)=>k).map(k=>raw.map(r=>r.map(u=>cc(u[k+1])))),totalMark:rawMark.map(cc),
rawFixed:raw.map(r=>r.map(u=>u.map(v=>v.map(String)))), ref:ref[0][0].toString()});

// Exact phase and interval results in X3_NATIVE_PARALLEL_CURVATURE_ANCHOR.md.
