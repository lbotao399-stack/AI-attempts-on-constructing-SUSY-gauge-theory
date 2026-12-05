// Exact finite-field Kramers blocks and angular Schur determinant replay.
const p=1009,m=x=>((x%p)+p)%p,iv=x=>{x=m(x);if(!x)throw Error("zero");let r=1;for(let n=p-2;n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;};
const tr=a=>a[0].map((_,j)=>a.map(r=>r[j])),dg=(...a)=>a.map((x,i)=>a.map((_,j)=>i===j?x:0));
const add=(a,b,c=1)=>a.map((r,i)=>r.map((x,j)=>m(x+c*b[i][j]))),sc=(a,c)=>a.map(r=>r.map(x=>m(c*x)));
const mm=(...a)=>a.reduce((u,b)=>u.map(r=>tr(b).map(c=>m(r.reduce((s,x,j)=>s+x*c[j],0)))));
function det(A){let b=A.map(r=>r.slice()),d=1;for(let i=0;i<b.length;i++){let j=b.findIndex((r,k)=>k>=i&&r[i]);if(j<0)return 0;if(j!==i){[b[j],b[i]]=[b[i],b[j]];d=m(-d);}const x=b[i][i],z=iv(x);d=m(d*x);for(let k=i+1;k<b.length;k++){const t=m(b[k][i]*z);for(let l=i;l<b.length;l++)b[k][l]=m(b[k][l]-t*b[i][l]);}}return d;}
const sq=x=>m(x*x);
let checks=0,checkedRawZeros=0;
const eq=(x,y)=>{if(Array.isArray(x)){x.forEach((v,i)=>eq(v,y[i]));return;}if(m(x-y))throw Error('nonzero '+[x,y]);checks++;};
for(let l=2;l<=18;l++)for(let v=19;v<=29;v++)for(let t=1;t<=11;t++)for(let eta=2;eta<=17;eta++){
 const f=iv(1+t*t),chi=m((1-t*t)*f),q=m(2*t*f),G=[[chi,q],[q,m(-chi)]],H=dg(l,v),P=dg(1,0),I=dg(1,1),rho=iv(v);
 eq(mm(G,G),I);
 const A=mm(G,H),S=mm(dg(iv(l),rho),G);
 eq(mm(A,S),I);
 const determinant=det(add(A,mm(G,P),eta));
 eq(determinant,m(det(A)*(1+eta*iv(l))));
 const full=det(add(I,S,eta)),tar=m(1+eta*chi*(iv(l)-rho)-eta*eta*iv(l)*rho);
 eq(full,tar);
 const R=sc(add(S,tr(S)),iv(2));eq(det(R),m(-chi*chi*rho*iv(l) - sq(m(q*(iv(l)+rho)*iv(2)))));
 // Duplicating each scalar coordinate gives its two complex Kramers directions.
 const lift=M=>M.flatMap(r=>[r.flatMap(x=>[x,0]),r.flatMap(x=>[0,x])]);
 eq(det(lift(add(A,mm(G,P),eta))),sq(determinant));eq(det(lift(add(I,S,eta))),sq(full));
}
for(let a=1;a<=20;a++)for(let h=0;h<=9;h++)for(let j=1;j<=12;j++)for(let t=1;t<=9;t++){
 const K=[[h,j],[j,t]],B=dg(a,a+7),Bi=dg(iv(a),iv(a+7)),Y=[[j+t,a-h],[a+j,t*h]],S=add(K,mm(Y,Bi,tr(Y)));
 const M=S.map((r,i)=>[...r,...Y[i]]).concat(tr(Y).map((r,i)=>[...r,...B[i]]));
 eq(det(M),m(det(K)*det(B)));
 const L=[[1,0,...mm(Y,Bi)[0]],[0,1,...mm(Y,Bi)[1]],[0,0,1,0],[0,0,0,1]];
 const M0=K.map(r=>[...r,0,0]).concat(B.map(r=>[0,0,...r]));
 eq(mm(L,M0,tr(L)),M);
 if(!det(K)){checkedRawZeros++;const Kreg=add(K,dg(1,0),1);
  const SR=add(Kreg,mm(Y,Bi,tr(Y)));
  const MR=SR.map((r,i)=>[...r,...Y[i]]).concat(tr(Y).map((r,i)=>[...r,...B[i]]));
  eq(det(MR),m(det(B)*det(Kreg)));
 }
}
if(!checkedRawZeros)throw Error('missing original singular cases');
console.log(checks+' exact linear/PSD Kramers and angular Schur checks; '+checkedRawZeros+' singular Schur fixtures');
