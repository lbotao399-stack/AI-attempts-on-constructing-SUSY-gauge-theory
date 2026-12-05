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
 const trig=t=>{const d=inv(m(1+t*t));return [m((1-t*t)*d),m(2*t*d)];};
 for(const k of [1,3,5,7,9,11,15,17]){
   const [ct,st]=trig(m(k*inv(41))),a=m(1-ct);
   const [cf,sf]=trig(m((k+1)*inv(97))),[cp,sp]=trig(m((k+3)*inv(31))),[c4,s4]=trig(m((2*k+1)*inv(23)));
   const J1sq=prod(J[0],J[0]),J3sq=prod(J[2],J[2]),C1=minus(u,scale(a,J1sq));
   const W12=scale(a,minus(u,J3sq));
   const C3=minus(u,scale(m(1-cf),J3sq));
   const W3=plus(minus(u,scale(cf,C3)),scale(m(sf*sf),J[2]));
   const H3=plus(scale(sf,C3),scale(m(cf*sf),J[2]));
   const d0=plus(plus(plus(W12,W3),scale(m(1-c4),u)),scale(ii,plus(plus(scale(st,K0),prod(G[2],H3)),scale(s4,G[3]))));
   same(prod(prod(P,d0),Q),nul,"base full AP reduction");
   same(prod(prod(Q,d0),P),nul,"base full AP coreduction");
   const dW=plus(scale(m(1-cp),C1),scale(m(sp*st),J[0]));
   const dK=scale(ii,prod(G[0],plus(scale(sp,C1),scale(m((cp-1)*st),J[0]))));
   const diff=plus(dW,dK);
   same(prod(prod(P,diff),P),prod(prod(P,minus(scale(m(1-cp),C1),scale(m(ii*a*sp),prod(G[0],J1sq)))),P),"exact suppressed P derivative");
   const d=plus(d0,diff),Dinv=inverse(d),Aqinv=inverse(plus(prod(prod(Q,d),Q),P));
   if(!Dinv||!Aqinv){skips++;continue;}
   const E=prod(prod(P,d),Q),F=prod(prod(Q,d),P);
   const Schur=plus(minus(prod(prod(P,d),P),prod(prod(E,Aqinv),F)),Q);
   const Sinv=inverse(Schur);if(!Sinv)throw Error("Schur expected invertible");
   same(prod(prod(P,Dinv),P),prod(prod(P,Sinv),P),"original full AP selected inverse");
 }
}
console.log(checks+" exact full spin-color/symbol/Schur assertions passed; "+skips+" singular finite-field fixtures skipped.");
