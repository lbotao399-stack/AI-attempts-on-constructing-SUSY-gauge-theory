// Exact finite-field check for spin-color projectors, original symbols and Schur blocks.
let checks=0,skips=0;
for(const p of [1009,1013,1021]){
 const m=x=>((x%p)+p)%p;
 const ii=Array.from({length:p},(_,j)=>j).find(j=>m(j*j)===p-1);
 if(ii===undefined)throw Error("prime lacks imaginary unit");
 const inv=x=>{let n=p-2,z=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)z=m(z*x);return z;};
 const I=d=>Array.from({length:d},(_,i)=>Array.from({length:d},(_,j)=>+(i===j)));
 const zeros=(d,e=d)=>Array.from({length:d},()=>new Array(e).fill(0));
 const plus=(A,B)=>A.map((r,i)=>r.map((a,j)=>m(a+B[i][j]))),scale=(f,A)=>A.map(r=>r.map(a=>m(f*a)));
 const minus=(A,B)=>plus(A,scale(-1,B));
 const prod=(A,B)=>A.map((r,i)=>B[0].map((_,j)=>m(r.reduce((s,a,k)=>s+a*B[k][j],0))));
 const kron=(A,B)=>A.flatMap(r=>B.map(s=>r.flatMap(a=>s.map(b=>m(a*b)))));
 const same=(A,B,str)=>{for(let i=0;i<A.length;i++)for(let j=0;j<A[0].length;j++){checks++;if(m(A[i][j])!==m(B[i][j]))throw Error(str+" "+i+","+j+" prime "+p);}};
 function inverse(A){
  const n=A.length,X=A.map((r,i)=>r.concat(I(n)[i]));
  for(let i=0;i<n;i++){let j=i;while(j<n&&!X[j][i])j++;if(j===n)return null;
   [X[i],X[j]]=[X[j],X[i]];const u=inv(X[i][i]);X[i]=X[i].map(a=>m(u*a));
   for(let k=0;k<n;k++)if(k!==i){const x=X[k][i];X[k]=X[k].map((a,l)=>m(a-x*X[i][l]));}
  }return X.map(r=>r.slice(n));
 }
 const sig1=[[0,1],[1,0]],sig2=[[0,m(-ii)],[ii,0]],sig3=[[1,0],[0,p-1]];
 const g=[kron(sig1,I(2)),kron(sig2,I(2)),kron(sig3,sig1),kron(sig3,sig2)];
 const js=[[[0,0,0],[0,0,-1],[0,1,0]],[[0,0,1],[0,0,0],[-1,0,0]],[[0,-1,0],[1,0,0],[0,0,0]]].map(A=>scale(ii,A));
 const J=js.map(A=>kron(I(4),A)),G=g.map(A=>kron(A,I(3))),u=I(12),nul=zeros(12);
 const K0=plus(prod(G[0],J[0]),prod(G[1],J[1])),R=scale(ii,prod(G[0],G[1])), Ksq=prod(K0,K0);
 const Q=scale(inv(2),Ksq),P=minus(u,Q);
 same(Ksq,plus(minus(scale(2,u),prod(J[2],J[2])),prod(R,J[2])),"exact spin-color square");
 same(prod(P,P),P,"extremal projection");
 same(prod(P,K0),nul,"zero kinetic kernel");
 same(prod(Q,Ksq),scale(2,Q),"complementary squared gap");
 same(prod(prod(P,J[0]),P),nul,"direct Wilson linear vanishes");
 same(prod(prod(P,prod(G[0],J[0])),P),nul,"direct shifted-background kinetic vanishes");
 same(prod(prod(P,G[0]),P),nul,"unsuppressed gamma term vanishes");

 const anti=(A,B)=>plus(prod(A,B),prod(B,A));
 const J3=J[2],L=prod(P,scale(inv(2),minus(u,J3)));
 same(prod(L,L),L,"original mark sector");
 same(prod(K0,L),nul,"extremal source mode");
 same(prod(plus(u,J3),L),nul,"toron cancellation");
 const TOR=prod(G[2],plus(u,J3));
 same(anti(G[0],TOR),nul,"transverse vs toron");
 for(let k=1;k<=24;k++){
  const c=m(k*inv(19)),q=m((k+11)*inv(61)),f=m((2*k+1)*inv(73));
  const T=scale(f,TOR),A=plus(scale(q,G[0]),T);
  same(prod(A,A),plus(scale(m(q*q),u),prod(T,T)),"unperturbed lower-gap algebra");
  const H=plus(A,scale(c,K0)),H2=prod(H,H);
  same(prod(plus(T,scale(c,K0)),L),nul,"zero momentum selected mark");
  same(anti(G[3],H),nul,"AP anticommutation");
  same(prod(G[3],H2),prod(H2,G[3]),"midpoint spectral calculus");
  const t=scale(m((k+3)*inv(29)),G[3]),s=scale(inv(36),H),a=m(k+(k-13)*inv(43));
  const X=plus(t,s),D=plus(scale(a,u),scale(ii,X)),C=minus(scale(a,u),scale(ii,X));
  same(prod(X,X),plus(prod(t,t),prod(s,s)),"complete squared kinetic");
  const den=plus(scale(m(a*a),u),prod(X,X));
  same(prod(D,C),den,"complete numerator squared denominator");
  const d=inverse(den),i=inverse(D);
  if(!d||!i){skips++;continue;}
  same(prod(C,d),i,"whole ideal inverse");
  const geom=(Gx,j,p0,theta)=>{
   const h=plus(scale(p0,u),scale(theta,j));
   const f1=scale(ii,h),b1=scale(-ii,h);
   return plus(scale(-inv(2),plus(f1,b1)),prod(Gx,scale(inv(2),minus(f1,b1))));
  };
  same(plus(plus(geom(G[0],J[0],q,c),geom(G[1],J[1],0,c)),geom(G[2],J3,f,f)),scale(ii,H),"exact first derivative of geometric Wilson hopping");
 }
}
console.log(checks+" exact full spin-color/weak curvature/Weyl/midpoint assertions passed; "+skips+" singular modular fixtures skipped.");
