// Exact finite-field taper and contact replay; gap and locality are analytic.
const p=1009,m=x=>((x%p)+p)%p,iv=x=>{x=m(x);if(!x)throw Error('zero');let r=1;for(let n=p-2;n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;};
const tr=a=>a[0].map((_,j)=>a.map(r=>r[j])),dg=(...a)=>a.map((x,i)=>a.map((_,j)=>i===j?x:0));
const add=(a,b,c=1)=>a.map((r,i)=>r.map((x,j)=>m(x+c*b[i][j]))),sc=(a,c)=>a.map(r=>r.map(x=>m(c*x)));
const mm=(...a)=>a.reduce((u,b)=>u.map(r=>tr(b).map(c=>m(r.reduce((s,x,j)=>s+x*c[j],0))))),sq=a=>mm(tr(a),a)[0][0];
const I=dg(1,1,1,1),I2=dg(1,1),O=[[0,0,0,0],[0,0,0,0]];
function inv(a){let n=a.length,b=a.map((r,i)=>[...r,...r.map((_,j)=>i===j?1:0)]);for(let i=0;i<n;i++){let j=b.findIndex((r,k)=>k>=i&&r[i]);if(j<0)return null;[b[i],b[j]]=[b[j],b[i]];const x=iv(b[i][i]);b[i]=b[i].map(v=>m(x*v));for(let k=0;k<n;k++)if(k!==i){let u=b[k][i];b[k]=b[k].map((v,l)=>m(v-u*b[i][l]));}}return b.map(r=>r.slice(n));}
const ci=t=>[m(2*t*iv(1+t*t)),m((1-t*t)*iv(1+t*t))];
let n=0,zeros=0;
function eq(a,b){if(Array.isArray(a)){a.forEach((x,i)=>eq(x,b[i]));return;}if(m(a-b))throw Error("failed "+[a,b,n]);n++;}

const re=a=>sc(add(a,tr(a)),iv(2)), Gm=dg(1,1,-1,-1);
function det(A){let b=A.map(r=>r.slice()),d=1;for(let i=0;i<b.length;i++){let j=b.findIndex((r,k)=>k>=i&&r[i]);if(j<0)return 0;if(j!==i){[b[j],b[i]]=[b[i],b[j]];d=m(-d);}const x=b[i][i],z=iv(x);d=m(d*x);for(let k=i+1;k<b.length;k++){const t=m(b[k][i]*z);for(let l=i;l<b.length;l++)b[k][l]=m(b[k][l]-t*b[i][l]);}}return d;}
for(let j=0;j<=8;j++)for(let k=10;k<=16;k++)for(let b=2;b<=8;b++)for(let h=2;h<=7;h++){
 const [u,z0]=ci(j),[w,z]=ci(k),[s,c]=ci(h),a=iv(b),e=iv(b+1),t=iv(b+h+2);
 const D=[[u*u,0,u*z0,0],[0,w*w,0,w*z],[-u*z0,0,u*u,0],[0,-w*z,0,w*w]].map(r=>r.map(m));
 const Q=[[c,s,0,0],[0,0,c,s]],U=tr(Q),P=mm(U,Q),F=add(I,P,-1);
 const A=add(D,P,a),G=inv(A),RR=mm(tr(A),A),LL=mm(A,tr(A));
 const R0=inv(add(RR,I,m(t*t))),L0=inv(add(LL,I,m(t*t)));if(!R0||!L0||!G)continue;
 const R=sc(R0,m(t*t)),L=sc(L0,m(t*t)),B=sc(mm(F,add(mm(L,L),mm(R,R)),F),iv(2)),T=inv(add(A,B,e));if(!T)continue;
 if(!j){
  zeros++;const Hi=[1,3],Zi=[0,2],DH=Hi.map(ii=>Hi.map(jj=>D[ii][jj])),QH=Q.map(row=>Hi.map(jj=>row[jj])),UZ=Q.map(row=>Zi.map(jj=>row[jj]));
  const DHinv=inv(DH),M=add(I2,mm(QH,DHinv,tr(QH)),a),Mi=inv(M);
  if(Mi){
   const K=mm(tr(UZ),Mi,UZ),KI=inv(K);
   eq(det(A),m(m(det(DH)*det(M))*m(a*a*det(K))));
   const aa=[[j+h],[k+b],[h],[b+h]], fH=Hi.map(jj=>aa[jj]), fZ=Zi.map(jj=>aa[jj]),gsource=mm(QH,DHinv,fH);
   const xZ=mm(KI,add(sc(fZ,iv(a)),mm(tr(UZ),Mi,gsource),-1)), y=mm(Mi,add(mm(UZ,xZ),gsource)),xH=mm(DHinv,add(fH,mm(tr(QH),y),-a));
   const xA=mm(G,aa);eq(xZ,Zi.map(jj=>xA[jj]));eq(xH,Hi.map(jj=>xA[jj]));eq(y,mm(Q,xA));
  }
 }
 eq(mm(Gm,A,Gm),tr(A));eq(mm(Gm,R,Gm),L);eq(mm(Gm,B,Gm),B);
 eq(mm(Q,B),O);eq(add(mm(tr(mm(L,F)),mm(L,F)),mm(tr(mm(R,F)),mm(R,F))),sc(B,2));
 eq(mm(G,L),mm(R,G));eq(mm(tr(G),R),mm(L,tr(G)));eq(re(G),re(tr(G)));
 const nu=[[h+j],[k+j+b]],x=mm(T,U,nu),v=mm(B,x),r1=mm(F,R,R,F,x),r2=mm(F,L,L,F,x);
 eq(sc(add(r1,r2),iv(2)),v);
 const Dg=sc(mm(Q,add(G,T,-1),U),a);eq(mm(Dg,nu),sc(mm(Q,G,v),m(a*e)));
 const cv=mm(G,v),d=sc(mm(Q,cv),m(a*e)),pc=sc(mm(P,cv),a);
 eq(m(m(a*e*e)*mm(tr(v),cv)[0][0]),m(sq(d)+m(a*e*e)*sq(add(v,pc,-1))));
 eq(mm(tr(G),re(A),G),re(G));eq(mm(G,re(A),tr(G)),re(G));
 const Bdry=mm(Gm,A);eq(tr(Bdry),Bdry);
}
if(zeros<100)throw Error("missing bare D-zero fixtures");
console.log(n+' exact two-sided original-pivot taper/contact identities, including '+zeros+' exact D-zero regular pivots');
