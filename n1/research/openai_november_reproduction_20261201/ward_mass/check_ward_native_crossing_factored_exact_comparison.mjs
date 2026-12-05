// Native N36 AP Ward E/B island-spin cofactor replay, exact modular field.
// The orbit averages test the algebra; they are not numerical Haar substitutes.
const N=36,P=65521;
const M=x=>((x%P)+P)%P, A=(x,y)=>M(x+y),s=(x,y)=>M(x-y),m=(x,y)=>M(x*y);
const pow=(x,n)=>{let z=1;for(x=M(x);n;n>>=1,x=m(x,x))if(n&1)z=m(z,x);return z;};
function inv(x){if(!M(x))throw Error("zero denominator");return pow(x,P-2);}
const f=(x,y)=>m(x,inv(y)),half=inv(2);
const gen=Array.from({length:P},(_,i)=>i).find(g=>g>1&&[2,3,5,7,13].every(p=>pow(g,(P-1)/p)!==1));
const zeta=pow(gen,(P-1)/72),J=pow(gen,(P-1)/4),C=t=>m(half,A(pow(zeta,M72(t)),pow(zeta,M72(-t)))),S=t=>f(s(pow(zeta,M72(t)),pow(zeta,M72(-t))),2*J);
function M72(t){return ((t%72)+72)%72;}
const nodes=Array.from({length:19},(_,j)=>[C(2*j),S(2*j),j===0||j===18?1:2]);
const tset=Array.from({length:27},(_,j)=>j-13),z0=()=>[0,0,0,0],xset=[-1,0,1];
const kern=Object.fromEntries(tset.flatMap(t=>xset.map(x=>[[t,x],z0()])));
const neu=Object.fromEntries([11,12,13].map(t=>[t,[0,0,0,0,0]]));
const mass=f(-1,350);let modes=0;
for(const [c1,s1,w1] of nodes)for(const [c2,s2,w2] of nodes)for(const [c3,s3,w3] of nodes){
 const s12=m(s1,s1),st=A(m(s2,s2),m(s3,s3)),w=M(4+mass-c1-c2-c3),W=M(w*w+1+s12+st);
 const R=N/2,q=[1,W],w2s=m(w,w);
 for(let j=2;j<R;j++)q.push(s(m(W,q[j-1]),m(w2s,q[j-2])));
 const d=inv(s(m(W,q[R-1]),m(2*w2s,q[R-2])));
 const gg=Array.from({length:R+1},(_,k)=>k===R?0:m(d,m(pow(w,k),q[R-k-1])));
 function H(t){const j=Math.floor(t/N),k=t-j*N;return M((j%2?-1:1)*(k>R?-gg[N-k]:gg[k]));}
 for(let k=0;k<N;k++)if(M(W*H(k)-w*M(H(k-1)+H(k+1)))!==+(k===0))throw Error("native AP scalar");
 modes++;
 const wt=w1*w2*w3;
 for(const t of tset){
  const y=H(t),up=H(t+1),dn=H(t-1),a=s(m(w,y),m(half,A(up,dn))),b=m(half,s(dn,up)),ff=m(s12,y);
  for(const x of xset){const k=kern[[t,x]],c=x===0?1:c1;
   k[0]=A(k[0],m(wt,m(A(a,b),c)));k[1]=A(k[1],m(wt,m(s(a,b),c)));k[2]=A(k[2],m(x*wt,ff));k[3]=A(k[3],m(wt,m(m(st,y),c)));
  }
  if(t>=11){const np=2*(1+c1),mr=m(np,st);
   const r=[m(s(a,b),np),m(A(a,b),mr),m(s(a,b),mr),m(A(a,b),np),m(y,mr)];
   r.forEach((z,i)=>neu[t][i]=A(neu[t][i],m(z,wt)));
  }
 }
}
const V3=inv(N**3);for(const a of Object.values(kern))for(let i=0;i<a.length;i++)a[i]=m(a[i],V3);
for(const a of Object.values(neu))for(let i=0;i<a.length;i++)a[i]=m(a[i],V3);
const site=[[0,0],[0,1],[11,0],[11,1],[5,0],[5,1],[6,0],[6,1]];
const island=i=>i<2?0:i<4?1:2;
const I=i=>[Math.floor(i/3),i%3],eta=j=>j%2?-1:1;
const k=(a,b)=>kern[[a[0]-b[0],a[1]-b[1]]], free=(a,b)=>{const [p,q,g]=k(a,b);return [[p,g],[g,q]];},T=(a,b)=>k(a,b)[3];
function left(a,mag,u,j){
 const y=site[j^1],rs=mag?[0,1].map(t=>t===1-u?2*T(a,y):0):free(a,y)[u];
 return m(-half,A(rs[0],m(eta(j),rs[1])));
}
const cap=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>A(left(site[i],0,0,j),m(eta(i),left(site[i],0,1,j)))));
const cases=[[11,-1,10,0,0,1],[11,1,12,0,0,1],[11,0,11,1,1,1],[12,0,12,0,1,-1],[12,-1,11,1,0,1],[13,-1,12,0,0,-1]];
const specs=cases.flatMap(([lag,t,s0,L,R,sgn])=>[0,1].map(u=>{
 const v=L?u:1-u,vr=R?u:1-u,sig=u?-1:1,nu=neu[lag];
 const b0=Array.from({length:8},(_,i)=>{
  let z=0;for(const h of [0,1])for(const y of [0,1])z=A(z,m(h?eta(i):1,R?h===1-vr?-2*T(site[i],[t,y]):0:sig*free(site[i],[t,y])[h][vr]));
  return z;
 });
 const left0=Array.from({length:8},(_,j)=>m(L?1:sig,A(left([s0,0],L,v,j),left([s0,1],L,v,j))));
 const r0=L===R?m(nu[L?(u===0?1:2):(u===0?0:3)],L?4:1):m(nu[4],2*sig*(L?1:-1));
 return {lag,L,R,sgn,u,b0,left0,r0};
}));
const ep=(a,b)=>+(a===b);
const eps=(a,c,b)=>(a===c||a===b||b===c)?0:((a===(c+2)%3)?1:-1);
function rot([b,u],sig){
 const r=M(u.reduce((v,x)=>v+x*x,0));
 return [0,1,2].map(a=>[0,1,2].map(c=>M(2*(u[a]*u[c]-ep(a,c)*r)+2*sig*b*[0,1,2].reduce((z,j)=>z+eps(a,j,c)*u[j],0))));
}
function det(B){
 const A=B.map(row=>row.slice()),n=A.length;let q=1;
 for(let i=0;i<n;i++){
  let j=i;while(j<n&&!A[j][i])j++;if(j===n)return 0;
  if(j!==i){[A[i],A[j]]=[A[j],A[i]];q=M(-q);}
  const d=A[i][i],z=inv(d);q=m(q,d);
  for(let j=i+1;j<n;j++)if(A[j][i]){
   const w=m(z,A[j][i]);for(let k=i+1;k<n;k++)A[j][k]=s(A[j][k],m(w,A[i][k]));
  }
 }
 return q;
}
let checks=0;function ck(a,b,l){if(M(a-b))throw Error(l+" "+a+" "+b);checks++;}
const v1=f(40,401),b1=f(399,401), v5=f(24,145),b5=f(143,145);
const axes=[0,1,2].flatMap(c=>[-1,1].map(sg=>[0,1,2].map(i=>i===c?m(v1,sg):0)));
const spec=[[b5,[0,v5,0]],[b5,[0,0,v5]]],flat=[[1,[0,0,0]],[1,[0,0,0]]];
const all=Array.from({length:24},(_,i)=>i);
function evalNative(a,b,spec,la,useS=true){
 const qs=[[b1,a],[b1,b],...spec],g=site.map((_,i)=>rot(qs[i>>1],i%2?1:-1));
 const lv=(i,j)=>i===j?1:la;
 const X=all.map(i=>all.map(j=>{const [r,c]=I(i),[s,d]=I(j);return A(ep(i,j),m(m(lv(island(r),island(s)),cap[r][s]),g[s][c][d]));}));
 const u0=(a,b)=>M(a.reduce((z,p,i)=>z+p*b[i],0)),ab=u0(a,b),fp=f(b1*b1,8*N**4);
 const rows=Object.fromEntries([11,12,13].map(t=>[t,[[0,0,0,0],[0,0,0,0]]]));
 const qa=det(X);
 for(const {lag,L,R,sgn,u,b0,left0,r0} of specs){
  const B=all.map(i=>{const [j,c]=I(i);return m(lv(island(j),0),m(a[c],b0[j]));});
  const T=all.map(i=>{const [j,d]=I(i);return m(lv(1,island(j)),m(left0[j],M(b.reduce((z,v,c)=>z+v*g[j][c][d],0))));});
  const free=m(la,m(ab,r0)),q=det(X.map((r,i)=>r.concat(B[i])).concat([T.concat(free)]));
  rows[lag][u][2*L+R]=A(rows[lag][u][2*L+R],m(sgn,m(q,fp)));
 }
 const e=(t,u)=>A(rows[t][u][0],rows[t][u][1]),b0=(t,u)=>A(rows[t][u][2],rows[t][u][3]);
 return [...[0,1].map(u=>m(half,s(e(13,u),e(11,u)))),...[0,1].map(u=>m(half,s(s(b0(13,u),e(13,u)),s(b0(11,u),e(11,u))))),...rows[12].map(v=>M(v.reduce((a,b)=>a+b,0))),qa];
}
function mean(spec,t){
 let x=Array(7).fill(0);
 for(const a of axes)for(const b of axes){const r=evalNative(a,b,spec,t);for(let i=0;i<7;i++)x[i]=A(x[i],r[i]);}
 return x.map(z=>f(z,36));
}
// Forward differences imply the first coefficients as well as all degrees without
// presuming an even-power pattern in this three-island problem.
function coefficients(vals){
 let v=vals.slice(), q=[1], z=Array(vals.length).fill(0);
 for(let n=0;n<vals.length;n++){
  for(let j=0;j<q.length;j++)z[j]=A(z[j],m(q[j],v[0]));
  v=v.slice(1).map((x,i)=>s(x,v[i]));
  const a=Array(q.length+1).fill(0);
  for(let j=0;j<q.length;j++){a[j]=s(a[j],m(n,q[j]));a[j+1]=A(a[j+1],q[j]);}
  q=a.map(x=>f(x,n+1));
 }
 return z;
}
const V=Array.from({length:26},(_,t)=>mean(spec,t)),coefs=V[0].map((_,i)=>coefficients(V.map(r=>r[i])));
for(const t of [27,29,31]){
 const v=mean(spec,t);
 for(let i=0;i<7;i++)ck(v[i],M(coefs[i].reduce((a,c,k)=>M(a+c*pow(t,k)),0)),"Ward border polynomial");
}
for(let i=0;i<6;i++)for(let j=0;j<3;j++)ck(coefs[i][j],0,"no 0/1/2 crossings");
const us=Array.from({length:26},(_,t)=>mean(flat,t));
const coefFlat=us[0].map((_,i)=>coefficients(us.map(r=>r[i])));
const sg5=site.slice(4).map((_,i)=>rot(spec[i>>1],i%2?1:-1));
const sv=Array.from({length:12},(_,i)=>Array.from({length:12},(_,j)=>A(ep(i,j),m(cap[4+I(i)[0]][4+I(j)[0]],sg5[I(j)[0]][I(i)[1]][I(j)[1]]))));
const sea=det(sv);
for(let i=0;i<6;i++)ck(coefs[i][3],m(sea,coefFlat[i][3]),"three crossings spectator vacuum factor");
if(!coefs.slice(0,6).some(c=>c[3]))throw Error("zero native cubic channel");
const cf=f(2*m(m(b1,b1),m(v1,v1)),3);
for(const o of [-1,1])for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++){
 const avg=f(axes.reduce((z,u)=>A(z,m(m(b1,u[c]),rot([b1,u],o)[a][b])),0),6);
 ck(avg,m(o*eps(a,c,b),cf),"first local cubic epsilon");
}

const addM=(X,Y,sg=1)=>X.map((r,i)=>r.map((v,j)=>A(v,m(sg,Y[i][j]))));
const mm=(X,Y)=>X.map(r=>Y[0].map((_,j)=>M(r.reduce((z,p,k)=>z+m(p,Y[k][j]),0))));
const dot=(X,Y)=>M(X.reduce((z,v,j)=>z+m(v,Y[j]),0)), tr=X=>M(X.reduce((z,v,j)=>z+v[j],0));
const plusV=(x,y,sg=1)=>x.map((v,i)=>A(v,m(sg,y[i]))), mv=(x,y)=>x.map(r=>dot(r,y));
function inverse(B){
 let n=B.length, A=B.map((r,i)=>r.concat(B.map((_,j)=>ep(i,j))));
 for(let i=0;i<n;i++){
  let j=i;while(j<n&&!A[j][i])j++;if(j===n)throw Error("singular local");
  [A[i],A[j]]=[A[j],A[i]];
  const d=inv(A[i][i]);for(let k=i;k<2*n;k++)A[i][k]=m(d,A[i][k]);
  for(let j=0;j<n;j++)if(j!==i&&A[j][i]){const g=A[j][i];for(let k=i;k<2*n;k++)A[j][k]=s(A[j][k],m(g,A[i][k]));}
 }
 return A.map(r=>r.slice(n));
}
function cubic(a,b){
 const qs=[[b1,a],[b1,b]],g=site.slice(0,4).map((_,i)=>rot(qs[i>>1],i%2?1:-1));
 const n=6,Z=Array.from({length:n},(_,i)=>i);
 const W=(A,B)=>Z.map(i=>Z.map(j=>{const [r,c]=I(i+n*A),[s,d]=I(j+n*B);return A===B?M(ep(i,j)+m(cap[r][s],g[s][c][d])):m(cap[r][s],g[s][c][d]);}));
 const A0=W(0,0),B0=W(1,1),a0=inverse(A0),b0=inverse(B0),X=mm(a0,W(0,1)),Y=mm(b0,W(1,0)),
 dv=m(det(A0),det(B0)),trace=tr(mm(Y,X));
 const ab=dot(a,b),fp=f(b1*b1,8*N**4);
 const rows=Object.fromEntries([11,12,13].map(t=>[t,[[0,0,0,0],[0,0,0,0]]]));
 for(const z of specs){
  const {lag,L,R,sgn,u,b0:rhs,left0,r0}=z;
  const B=Array.from({length:12},(_,i)=>{const [j,c]=I(i);return m(a[c],rhs[j]);});
  const T=Array.from({length:12},(_,i)=>{const [j,d]=I(i);return m(left0[j],M(b.reduce((z,v,c)=>z+v*g[j][c][d],0)));});
  const av=mv(a0,B.slice(0,6)),ee=plusV(mv(b0,B.slice(6)),mv(Y,av),-1), xe=mv(X,ee);
  const l=M(m(ab,r0)-dot(T.slice(0,6),av)-dot(T.slice(6),ee));
  const c=M(dot(T.slice(0,6),xe)-dot(T.slice(6),mv(Y,xe))-m(l,trace));
  rows[lag][u][2*L+R]=A(rows[lag][u][2*L+R],m(sgn,m(c,m(fp,dv))));
 }
 const e=(t,u)=>A(rows[t][u][0],rows[t][u][1]),b0x=(t,u)=>A(rows[t][u][2],rows[t][u][3]);
 return [...[0,1].map(u=>m(half,s(e(13,u),e(11,u)))),...[0,1].map(u=>m(half,s(s(b0x(13,u),e(13,u)),s(b0x(11,u),e(11,u))))),...rows[12].map(v=>M(v.reduce((a,b)=>a+b,0)))];
}
const f3=Array(6).fill(0);
for(const a of axes)for(const b of axes){const z=cubic(a,b);for(let i=0;i<6;i++)f3[i]=A(f3[i],z[i]);}
for(let i=0;i<6;i++)ck(f(f3[i],36),coefFlat[i][3],"actual 6+6 local Schur coefficient");
console.log(JSON.stringify({schurCrossChecks:6,allExactChecks:checks,unscaledTwoMarkLeading:f3.map(t=>f(t,36))}));
console.log(JSON.stringify({prime:P,modes,checks,APClock:N,fixedSea:sea,markedBornEpsilon:cf,threeCross:coefs.slice(0,6).map(c=>c[3]),higherFour:coefs.slice(0,6).map(c=>c[4])}));

function evalFact(a,b,ss){
 const qs=[[b1,a],[b1,b],...ss],G=site.map((_,i)=>rot(qs[i>>1],i%2?1:-1));
 const jgrp=i=>i<6?0:i<12?1:2,
 sets=[all.slice(0,6),all.slice(6,12),all.slice(12)];
 const M0=all.map(i=>all.map(j=>{const [r,c]=I(i),[s,d]=I(j);return A(ep(i,j),m(cap[r][s],G[s][c][d]));}));
 const ds=sets.map(J=>J.map(i=>J.map(j=>M0[i][j]))),
  is=ds.map(inverse),
  fac=M(ds.map(det).reduce((p,v)=>m(p,v),1)*f(b1*b1,8*N**4));
 function local(v){return is.flatMap((a,j)=>mv(a,sets[j].map(k=>v[k])));}
 const Ht=all.map(j=>local(all.map(i=>jgrp(i)===jgrp(j)?0:M0[i][j])));
 const H=all.map(i=>all.map(j=>Ht[j][i]));
 const K=H.map((r,i)=>r.map((v,j)=>A(v,ep(i,j)))),ki=inverse(K),D=det(K);
 const ab=dot(a,b),rows=Object.fromEntries([11,12,13].map(t=>[t,[[0,0,0,0],[0,0,0,0]]]));
 for(const {lag,L,R,sgn,u,b0:rb,left0,r0} of specs){
  const x=all.map(i=>{const [j,c]=I(i);return m(a[c],rb[j]);}),bb=local(x),
   b0=bb.map((v,i)=>jgrp(i)===0?v:0),b1=bb.map((v,i)=>jgrp(i)!==0?v:0);
  const T=all.map(i=>{const [j,d]=I(i);return m(left0[j],M(b.reduce((z,v,c)=>z+v*G[j][c][d],0)));}),
   t0=T.map((v,i)=>jgrp(i)===1?v:0),t1=T.map((v,i)=>jgrp(i)!==1?v:0);
  const hb0=mv(H,b0),hb1=mv(H,b1),h2b0=mv(H,hb0),h2b1=mv(H,hb1),h3sc=mv(H,mv(H,mv(H,mv(ki,bb))));
  const q1=M(dot(t1,b0)+dot(t0,b1)-dot(t0,hb0)),q2=M(dot(t1,b1)-dot(t1,hb0)-dot(t0,hb1)+dot(t0,h2b0));
  const q3=M(-dot(t1,hb1)+dot(t1,h2b0)+dot(t0,h2b1)+dot(t1,h2b1)-dot(T,h3sc));
  const q=m(fac,M((D-1)*M(m(ab,r0)-q1-q2)-D*q3));
  rows[lag][u][2*L+R]=A(rows[lag][u][2*L+R],m(sgn,q));
 }
 const e=(t,u)=>A(rows[t][u][0],rows[t][u][1]),b0=(t,u)=>A(rows[t][u][2],rows[t][u][3]);
 return [...[0,1].map(u=>m(half,s(e(13,u),e(11,u)))),...[0,1].map(u=>m(half,s(s(b0(13,u),e(13,u)),s(b0(11,u),e(11,u))))),...rows[12].map(v=>M(v.reduce((a,b)=>a+b,0)))];
}
for(const pair of [[0,0],[0,3],[2,4],[5,3]]){
 const [a,b]=pair.map(i=>axes[i]), ori=Array.from({length:26},(_,t)=>evalNative(a,b,spec,t)),c=ori[0].map((_,i)=>coefficients(ori.map(r=>r[i]))),f=evalFact(a,b,spec);
 for(let i=0;i<6;i++)ck(f[i],M(ori[1][i]-c[i][1]-c[i][2]),"native exact crossing-factor subtraction");
}
console.log(JSON.stringify({fullCrossFactoredChecks:24,totalChecks:checks}));
const P3=[0,1,2],
 perm3=a=>!a.length?[[]]:a.flatMap((v,i)=>perm3(a.filter((_,j)=>j!==i)).map(q=>[v,...q]));
const orbit=perm3(P3).flatMap(q=>{
 const sg=q.reduce((v,j,i)=>v+q.slice(i+1).filter(k=>j>k).length,0)%2?-1:1;
 return [1,-1].flatMap(a=>[1,-1].map(b=>P3.map(i=>P3.map(j=>q[i]===j?[a,b,sg*a*b][i]:0))));
});
const vx=(R,v)=>R.map(r=>dot(r,v));
const qA=[v1,0,0],qB=[0,v1,0];
let acc=Array.from({length:26},()=>Array(7).fill(0)), af=Array(6).fill(0);
for(const R of orbit){
 const g=spec.map(([b,u])=>[b,vx(R,u)]);
 for(let j=0;j<26;j++){const v=evalNative(qA,qB,g,j);for(let i=0;i<7;i++)acc[j][i]=A(acc[j][i],f(v[i],24));}
 const r=evalFact(qA,qB,g);for(let i=0;i<6;i++)af[i]=A(af[i],f(r[i],24));
}
const cc=acc[0].map((_,i)=>coefficients(acc.map(r=>r[i])));
for(let i=0;i<6;i++){
 ck(cc[i][1],0,"perpendicular first cross");ck(cc[i][2],0,"perpendicular second cross after genuine orbit");
 ck(af[i],acc[1][i],"ordinary and subtracted at perpendicular node");
}
console.log(JSON.stringify({perpendicularChecks:18,totalChecks:checks,fullPerpendicular:af}));
