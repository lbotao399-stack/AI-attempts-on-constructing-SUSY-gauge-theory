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

 const J3=J[2],L=prod(P,scale(inv(2),minus(u,J3)));
 const anti=(A,B)=>plus(prod(A,B),prod(B,A));
 const V=minus(u,scale(2,prod(J3,J3))); // exp(i*pi J3)
 same(prod(V,V),u,"exact half-turn");
 same(prod(prod(V,K0),V),scale(-1,K0),"evenness action on K0");
 same(prod(V,L),scale(-1,L),"half-turn character of selected source");
 for(let k=1;k<=18;k++){
  const q=m(k*inv(19)),f=m((2*k+1)*inv(37));
  const x=m(q*q), d=m(f*f),y=m(x+d);
  const A=plus(scale(q,G[0]),scale(f,prod(G[2],plus(u,J3)))),A2=prod(A,A),E=anti(A,K0);
  const EL=prod(E,L);
  same(prod(A2,L),scale(x,L),"original baseline squared energy");
  same(prod(Ksq,L),nul,"K squared contribution annihilates source");
  same(EL,scale(2*q,prod(J[0],L)),"first perturbation vector");
  same(prod(A2,EL),scale(y,EL),"first perturbation only color-zero energy");
  same(prod(prod(L,prod(E,E)),L),scale(2*x,L),"exact selected transition mass");
  same(prod(L,EL),nul,"no first order diagonal");
  for(const z of [117,229,365]){
   const r=inverse(minus(scale(z,u),A2));
   if(!r){skips++;continue;}
   const r1=prod(prod(r,E),r);
   const r2=plus(prod(prod(r,E),r1),prod(prod(r,Ksq),r));
   same(prod(prod(L,r1),L),nul,"zero diagonal resolvent slope");
   const rx=inv(m(z-x)),ry=inv(m(z-y)),diff=m((ry-rx-d*rx*rx)*inv(m(d*d)));
   same(scale(m(rx*rx*ry),L),scale(diff,L),"exact repeated-node divided difference");
   same(prod(prod(L,r2),L),scale(m(2*x*diff),L),"selected second order complete resolvent");
  }
 }
}
console.log(checks+" exact curvature-contrast resolvent, spin-one weight and evenness assertions passed; "+skips+" modular skips.");
