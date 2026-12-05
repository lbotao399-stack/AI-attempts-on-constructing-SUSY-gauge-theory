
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


const qnodes=[[[3n,4n,0n,0n],[0n,1n,1n,-1n],[25n,3n]],[[1n,-1n,0n,1n],[0n,3n,4n,0n],[3n,25n]]];
const gm=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,v,k)=>s+v*B[k][j],0n)));
const gv=(A,v)=>A.map(r=>r.reduce((s,a,i)=>s+a*v[i],0n));
const Rz=[[0n,-1n,0n],[1n,0n,0n],[0n,0n,1n]],Rx=[[1n,0n,0n],[0n,0n,-1n],[0n,1n,0n]];
const Ot=Array.from({length:Nt},(_,i)=>((i===2||i===7)?Rz:(i===4||i===5)?Rx:Id3));
function path(t,s){
 let P=Id3,eps=t<s?1:-1;while(t!==s){const Q=gm(Ot[t],tr(Ot[t+eps]));P=gm(P,Q);t+=eps;}return P
}
const perm=[],sgn=[];
for(let t=0;t<Nt;t++)for(let a=0;a<4;a++)for(let j=0;j<3;j++){
 const k=Ot[t][j].findIndex(x=>x!==0n);perm.push(t*12+a*3+k);sgn.push(Ot[t][j][k]);
}
let matches=0,orientationDifferent=0;
for(const [q,r,d] of qnodes){
 const qs=[q,r],base=A.slice(0,n).map(row=>row.slice(0,n)),FF=[];
 for(let p=0;p<2;p++){
  const rotq=rot(qs[p]),U=kron(Cmp[0],rotq),V=kron(Cpp[0],tr(rotq)),o=12*p;
  for(let i=0;i<12;i++)for(let j=0;j<12;j++){const x=active[o+i],y=active[o+j];base[x][y]=add(base[x][y],sc(add(U[i][j],V[i][j]),-L/(2n*d[p])));}
  const w=qq[1],qqq=qs[p],F=[cm(qqq,w),cm(w,qd(qqq)),cm(qd(qqq),qd(w)),cm(qd(w),qqq)];
  FF[p]=[1,2,3].map(c=>F.reduce((z,v)=>z+v[c],0n)*75n*4225n/d[p]);
 }
 const dir=vals(qs,d),ft=[0n,0n,2032128n*300n];
 for(let g=0;g<2;g++){
  const base1=g?perm.map((x,i)=>perm.map((y,j)=>sc(base[x][y],sgn[i]*sgn[j]))):base;
  for(let s=-1;s<9;s++){
   let C=base1.map(row=>row.slice());
   if(s>=0){
    C=C.map(row=>row.concat([Z,Z]));C.push(Array(n+2).fill(Z),Array(n+2).fill(Z));
    for(let p=0;p<2;p++){
     const w=p? s%3:Math.floor(s/3), t0=p?7:2, t1=p?5:4,t=w===0?t0:t1;
     let f=w===1?ft:FF[p];
     if(g){
      if(w===2){
       const before=gv(Ot[t0],f),P=path(t0,t1),correct=gv(tr(P),before),wrong=gv(P,before),expected=gv(Ot[t1],f);
       if(!correct.every((v,i)=>v===expected[i]))throw Error("wrong temporal orientation");
       if(!wrong.every((v,i)=>v===expected[i]))orientationDifferent++;
       f=correct;
      }else f=gv(Ot[t],f);
     }
     const col=n+1-p;for(let a=0;a<3;a++){const row=12*t+(p?6:0)+a;C[row][col]=[p?-f[a]:f[a],0n];C[col][row]=neg(C[row][col]);}
    }
   }
   const [z,p]=elim(C,0,C.length,O,true,C.length);
   if(!eq(p?neg(z):z,dir[s+1]))throw Error("complete oriented Pf mismatch");
   matches++;
  }
 }
}
if(!orientationDifferent)throw Error("weak transport orientation fixture");
console.log({matches,orientationDifferent});

// Full original-order including noncommuting gauge transformed transport direction checks.
