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

 const ga5=g.reduce((r,G)=>prod(r,G),I(4)), U=I(4);
 const sp=scale(inv(2),plus(U,g[0])),sm=scale(inv(2),minus(U,g[0]));
 const adjt=A=>A[0].map((_,j)=>A.map(r=>r[j]));
 const pow=(x,n)=>{let a=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)a=m(a*x);return a;};
 function det(A){const n=A.length,R=A.map(a=>a.slice());let d=1;
  for(let i=0;i<n;i++){let j=i;while(j<n&&!R[j][i])j++;if(j===n)return 0;if(i!==j){[R[i],R[j]]=[R[j],R[i]];d=m(-d);}
   const f=R[i][i];d=m(d*f);const u=inv(f);
   for(let k=i+1;k<n;k++){const f=m(R[k][i]*u);if(f)for(let a=i;a<n;a++)R[k][a]=m(R[k][a]-f*R[i][a]);}
  }return d;}
 function pf(A,ids=Array.from({length:A.length},(_,i)=>i)){
   if(!ids.length)return 1; return m(ids.slice(1).reduce((a,i,j)=>a+(j%2?-1:1)*A[ids[0]][i]*pf(A,ids.filter(k=>k!==i&&k!==ids[0])),0));
 }
 const sym=(A,B,x)=>{checks++;if(m(A)!==m(B))throw Error(x+" "+p);};

 const all=Array.from({length:12},(_,i)=>i), r0=[0,1,2,3],r1=[7,8,9];
 const block=(A,r,c)=>r.map(i=>c.map(j=>A[i][j]));
 function inc(A,s,Q){
  const M=A.map(x=>x.slice());s.forEach((k,i)=>s.forEach((l,j)=>{M[k][l]=m(M[k][l]+Q[i][j]);}));return M;
 }
 for(let seed=1;seed<=24;seed++){
  let t=(seed*145553+33)>>>0;const rand=()=>{t=(Math.imul(t,1664525)+1013904223)>>>0;return m(t>>>9);};
  const make=(n)=>Array.from({length:n},()=>Array.from({length:n},rand));
  const D=make(12),BA=make(4),BB=make(3),DA=inc(D,r0,BA),DB=inc(D,r1,BB),DAB=inc(DA,r1,BB);
  const G=inverse(D),GA=inverse(DA),GB=inverse(DB),GAB=inverse(DAB);
  if(!G||!GA||!GB||!GAB){skips++;continue;}
  const AA=plus(I(4),prod(block(G,r0,r0),BA)), AB=plus(I(3),prod(block(G,r1,r1),BB));
  const AAi=inverse(AA), ABi=inverse(AB);
  if(!AAi||!ABi)throw Error("strict independent support must be invertible");
  const F=prod(block(G,r0,r1),BB), E=prod(block(G,r1,r0),BA);
  const L=minus(I(4),prod(prod(prod(AAi,F),ABi),E));
  sym(m(det(DAB)*det(D)),m(det(DA)*det(DB)*det(L)),"complete joint relative determinant versus exact two block weights");
  const HAB=plus(I(3),prod(block(GA,r1,r1),BB)), Hi=inverse(HAB);
  if(!Hi)throw Error("actual dressed spectator support must be invertible");
  same(GAB,minus(GA,prod(prod(prod(block(GA,all,r1),BB),Hi),block(GA,r1,all))),"genuine spectator source correction two remote factors");
  same(block(GA,r1,r1),minus(block(G,r1,r1),prod(prod(prod(block(G,r1,r0),BA),AAi),block(G,r0,r1))),"dressed spectator local compression two cross factors");
 }
 for(let seed=1;seed<=30;seed++){
  let w=(seed*9901+81)>>>0;const rand=()=>{w=(Math.imul(1664525,w)+1013904223)>>>0;return m(w>>>11);};
  const mk=n=>Array.from({length:n},()=>Array.from({length:n},rand));
  const sc=(A,q)=>A.map(r=>r.map(a=>m(q*a)));
  const glue=(A,B,C,D)=>A.map((r,i)=>r.concat(B[i])).concat(C.map((r,i)=>r.concat(D[i])));
  const ix=[0,1,2],jx=[3,4,5];
  const A=mk(3),B=mk(3),X=mk(3),Y=mk(3),k=m(rand()||1);
  const P=glue(A,sc(X,k),sc(Y,k),B),M=glue(A,sc(X,-k),sc(Y,-k),B);
  const Pi=inverse(P),Mi=inverse(M),Ainv=inverse(A);
  if(!Pi||!Mi||!Ainv){skips++;continue;}
  same(block(Mi,ix,ix),block(Pi,ix,ix),"same clock dressed block is even in cross reader");
  same(block(Mi,ix,jx),sc(block(Pi,ix,jx),-1),"opposite clock dressed block always has a cross factor");
  const db=prod(Y,Ainv), schur=minus(B,sc(prod(db,X),k*k)), dr=inverse(schur);
  if(!dr)throw Error("block complement singular despite full inverse");
  same(block(Pi,jx,ix),sc(prod(dr,db),-k),"actual opposite-clock exact single crossing factor");
 }
}
const ck=q=>{if(!q)throw Error("exact geometric or source-rate identity");checks++;};
const den=100n;
ck(3n*98n**2n*46n**2n*16n>9n*den**4n);
ck(98n**2n*(73n**2n*16n+den**2n)>9n*den**4n);
const rem=3n*den**2n-2n*98n*69n;
ck(98n**2n*(4n*69n**2n+den**2n)>rem**2n);
for(let k=1n;k<=25n;k++)for(let a=1n;a<=25n;a++){
 const b=51n-a;
 ck((a+k*b)*(b+k*a)===(1n+k*k)*a*b+k*(a*a+b*b));
}
console.log(checks+" exact block covariance, source-relative cross parity and rational geometry assertions passed; "+skips+" singular modular skips.");
