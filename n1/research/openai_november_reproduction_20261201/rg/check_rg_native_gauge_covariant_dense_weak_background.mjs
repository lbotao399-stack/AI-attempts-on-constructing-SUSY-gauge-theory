// Native AP Wilson finite-field replay and exact weighted path checks.
const P=1009, M=x=>((x%P)+P)%P;
const pow=(a,n)=>{let z=1;for(;n;n>>=1,a=M(a*a))if(n&1)z=M(z*a);return z;};
const inv=x=>{if(!M(x))throw Error("zero pivot");return pow(M(x),P-2);};
const ii=Array.from({length:P},(_,x)=>x).find(x=>M(x*x)===P-1);
const Z=(n,m)=>Array.from({length:n},()=>Array(m).fill(0));
const eye=n=>Z(n,n).map((r,i)=>(r[i]=1,r));
const add=(A,B,sg=1)=>A.map((r,i)=>r.map((u,j)=>M(u+sg*B[i][j])));
const mm=(A,B)=>{const C=Z(A.length,B[0].length);for(let i=0;i<A.length;i++)for(let k=0;k<B.length;k++)if(A[i][k])for(let j=0;j<B[0].length;j++)if(B[k][j])C[i][j]=M(C[i][j]+A[i][k]*B[k][j]);return C;};
function inverse(A) { const n=A.length,X=A.map((r,i)=>r.concat(eye(n)[i]));
 for(let j=0;j<n;j++){let i=j;while(i<n&&!X[i][j])i++;if(i===n)throw Error("singular");[X[i],X[j]]=[X[j],X[i]];
 const y=inv(X[j][j]);for(let k=j;k<2*n;k++)X[j][k]=M(X[j][k]*y);
 for(let i=0;i<n;i++)if(i!==j&&X[i][j]){const y=X[i][j];for(let k=j;k<2*n;k++)X[i][k]=M(X[i][k]-y*X[j][k]);}}
 return X.map(r=>r.slice(n)); }
const diag=(A,B)=>Z(A.length+B.length,A[0].length+B[0].length).map((r,i)=>r.map((_,j)=>i<A.length&&j<A[0].length?A[i][j]:i>=A.length&&j>=A[0].length?B[i-A.length][j-A[0].length]:0));
const tr=A=>A.reduce((r,a,i)=>M(r+a[i]),0), trans=A=>A[0].map((_,i)=>A.map(r=>r[i]));
const pick=(A,I,J)=>I.map(i=>J.map(j=>A[i][j]));
let checks=0;
function equal(a,b,tag){if(JSON.stringify(a)!==JSON.stringify(b))throw Error(tag);checks+=Array.isArray(a)?a.flat(5).length:1;}
const ten=(A,B)=>A.flatMap(r=>B.map(s=>r.flatMap(x=>s.map(y=>M(x*y)))));
const x=[[0,1],[1,0]], y=[[0,M(-ii)],[ii,0]],z=[[1,0],[0,P-1]],Id=eye(2);
const gs=[ten(x,Id),ten(y,Id),ten(z,x),ten(z,y)];
for(let a=0;a<4;a++)for(let b=0;b<4;b++) equal(add(mm(gs[a],gs[b]),mm(gs[b],gs[a])),eye(4).map(r=>r.map(x=>2*(a===b)*x)),"Clifford");
const dims=[6,2,1,1], points=Array.from({length:12},(_,i)=>[i>>1,i&1,0,0]);
const site=a=>2*a[0]+a[1], idx=(a,g,c)=>12*site(a)+3*g+c;
const move=(a,k,d)=>a.map((v,i)=>i===k?(v+d+dims[i])%dims[i]:v);
const R1=[[1,0,0],[0,0,P-1],[0,1,0]],R2=[[0,0,1],[0,1,0],[P-1,0,0]],R3=mm(R1,R2),C=eye(3);
for(const r of [R1,R2,R3])equal(mm(r,trans(r)),C,"adjoint");
const key=(a,k)=>site(a)+":"+k;
const A=[[[5,1,0,0],0,R1],[[1,0,0,0],1,R2]], B=[[[5,1,0,0],0,R3],[[3,0,0,0],1,R1]];
const mass=inv(6);
function wilson(L){let map=new Map(L.map(([a,k,r])=>[key(a,k),r])),n=12*points.length,D=eye(n).map(r=>r.map(u=>M(u*(mass+4))));let seams=0;
 for(const a of points)for(let k=0;k<4;k++)for(const o of [1,-1]){
  let b=move(a,k,o),seam=k===0&&(o===1?a[0]===dims[0]-1:a[0]===0),R=map.get(key(o===1?a:b,k))??C;
  if(seam&&R!==C)seams++;
  if(o===-1)R=trans(R);
  for(let g=0;g<4;g++)for(let h=0;h<4;h++)for(let c=0;c<3;c++)for(let d=0;d<3;d++)
   D[idx(a,g,c)][idx(b,h,d)]=M(D[idx(a,g,c)][idx(b,h,d)]-(seam?-1:1)*M(inv(2)*((g===h?1:0)-o*gs[k][g][h]))*R[c][d]);
 }
 return [D,seams];}
const endpoints=(a,k)=>[a,move(a,k,1)].flatMap(b=>Array.from({length:12},(_,u)=>12*site(b)+u));
const [D0]=wilson([]),G0=inverse(D0),X=endpoints([0,0,0,0],2).slice(0,12),Y=endpoints([3,1,0,0],2).slice(0,12);
const orig=G=>M(inv(2)*tr(mm(pick(G,X,Y),pick(G,Y,X))));
function replay(history){
 const [D,seams]=wilson(history);if(seams!==2)throw Error("native AP seam absent");
 const G=inverse(D),Is=history.map(([a,k])=>endpoints(a,k)),I=Is.flat(),J=Array.from({length:D.length},(_,i)=>i),De=add(D,D0,-1);
 if(new Set(I).size!==I.length)throw Error("chart overlap");
 const vs=Is.map(ix=>pick(De,ix,ix)),gds=Is.map(ix=>pick(G0,ix,ix));
 const vr=diag(...vs),gd=diag(...gds),gi=pick(G0,I,I),go=add(gi,gd,-1),dg=mm(gd,vr);
 const T=mm(vr,inverse(add(eye(I.length),dg))),N=inverse(add(eye(I.length),mm(go,T)));
 const pred=add(G0,mm(mm(pick(G0,J,I),mm(T,N)),pick(G0,I,J)),-1);
 equal(mm(D,G),eye(D.length),"direct inverse");
 equal(pred,G,"resummed Woodbury");
 equal(pick(pred,X,Y),pick(G,X,Y),"physical xy");
 equal(pick(pred,Y,X),pick(G,Y,X),"physical yx");
 return {D,G,H:orig(G)};
}
const U=replay(A),V=replay(B),J=Array.from({length:D0.length},(_,i)=>i),E=add(U.D,V.D,-1),DG=mm(mm(U.G,E),V.G).map(r=>r.map(x=>M(-x)));
equal(DG,add(U.G,V.G,-1),"two-history resolvent");
const Axy=pick(U.G,X,Y),Vyx=pick(V.G,Y,X),DX=pick(DG,X,Y),DY=pick(DG,Y,X);
const native=add(mm(DX,Vyx),mm(Axy,DY));
equal(M(inv(2)*tr(native)),M(U.H-V.H),"exact contact product");
if(U.H===V.H)throw Error("contact fixture degenerate");
let seed=19;
const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;};
const N0=101,d=(x,y)=>Math.max(...x.map((a,i)=>Math.min(Math.abs(a-y[i]),N0-Math.abs(a-y[i]))));
let wrapping=0,mid=0;
for(let j=0;j<20000;j++){
 const r=2+rnd(12),p=Array.from({length:r+1},()=>Array.from({length:4},()=>rnd(N0)));
 const ds=p.slice(1).map((b,i)=>d(p[i],b)),p0=d(p[0],p.at(-1)),k=ds.indexOf(Math.max(...ds));
 if(Math.abs(p[k][0]-p[k+1][0])>N0/2)wrapping++;
 if(k&&k<ds.length-1)mid++;
 const cube=x=>BigInt(x)**3n;
 if(cube(1+p0)>cube(r)*cube(1+ds[k]))throw Error("long edge");
 const cut=rnd(r),kernel=x=>cube(1+x);
 // For the separated probes, each changed site is charged once.
 const s=d(p[0],p[cut]),t=d(p[cut],p.at(-1));
 if(kernel(p0)>8n*(kernel(s)+kernel(t)))throw Error("two-probe thickness");
 checks+=2;
}
if(wrapping===0||mid===0)throw Error("missing geometry controls");
console.log(JSON.stringify({checks,prime:P,nativeDimension:D0.length,nativeContacts:[U.H,V.H],wrapping,mid}));


const check0=checks;
function cycRotation(axis,t){
 const den=inv(1+t*t),co=M((1-t*t)*den),si=M(2*t*den),i=(axis+1)%3,j=(axis+2)%3,R=eye(3);
 R[i][i]=co;R[j][j]=co;R[i][j]=M(-si);R[j][i]=si;return R;
}
const base=points.flatMap((a,i)=>[0,1,2,3].map(k=>[a,k,cycRotation((i+k)%3,2+i+3*k)]));
const baseMap=new Map(base.map(([a,k,r])=>[key(a,k),r]));
const strong=A.map(t=>t.slice()),J2=Array.from({length:D0.length},(_,i)=>i);
const strongMap=new Map(strong.map(([a,k,r])=>[key(a,k),r]));
const tape=base.map(([a,k,r])=>[a,k,strongMap.get(key(a,k))??r]);
const get=(a,k)=>baseMap.get(key(a,k))??C;
const [Db]=wilson(base),[Dtot]=wilson(tape);
const Gb=inverse(Db),Gt=inverse(Dtot);
const fromBase=mm(inverse(add(eye(D0.length),mm(G0,add(Db,D0,-1)))),G0);
equal(Gb,fromBase,"dense weak base resolvent");
const cids=strong.map(([a,k])=>endpoints(a,k)),CID=cids.flat(),diff=add(Dtot,Db,-1);
const Q=pick(diff,CID,CID),Mdiag=diag(...cids.map(is=>pick(Gb,is,is)));
const Xoff=add(pick(Gb,CID,CID),Mdiag,-1),T=mm(Q,inverse(add(eye(CID.length),mm(Mdiag,Q))));
const upd=mm(pick(Gb,J2,CID),mm(mm(T,inverse(add(eye(CID.length),mm(Xoff,T)))),pick(Gb,CID,J2)));
equal(add(Gb,upd,-1),Gt,"strong clusters on genuinely overlapping dense base");
const cG=points.map((a,i)=>cycRotation(i%3,i+3));
const gTape=tape.map(([a,k,r])=>[a,k,mm(mm(cG[site(a)],r),trans(cG[site(move(a,k,1))]))]);
const [Dg]=wilson(gTape),Gg=inverse(Dg);
const Gsite=cG.map(g=>ten(eye(4),g)).reduce((a,b)=>diag(a,b));
equal(Dg,mm(mm(Gsite,Dtot),trans(Gsite)),"periodic covariant Wilson transfer incl AP seam");
equal(Gg,mm(mm(Gsite,Gt),trans(Gsite)),"periodic gauge conjugation of inverse");
equal(orig(Gg),orig(Gt),"original gauge invariant mass source readout");
console.log(JSON.stringify({exactDenseGaugeChecks:checks-check0,actualDenseCutoff:D0.length,actualDenseLinks:base.length,changedStrongLinks:strong.length,physicalMassContact:orig(Gt)}));
