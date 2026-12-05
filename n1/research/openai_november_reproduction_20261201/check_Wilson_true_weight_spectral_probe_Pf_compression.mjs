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
 let C=null;
 for(let i=0;i<4&&!C;i++)for(let j=0;j<4&&!C;j++){
   const ij=prod(g[i],g[j]);if(JSON.stringify(adjt(ij))!==JSON.stringify(scale(-1,ij)))continue;
   if(g.every(G=>JSON.stringify(prod(ij,G))===JSON.stringify(scale(-1,prod(adjt(G),ij)))))C=ij;
 }
 if(!C)throw Error("real Clifford charge conjugation not found");
 same(adjt(prod(C,ga5)),scale(-1,prod(C,ga5)),"genuine pseudoscalar Majorana probe skew");
 for(let k=1;k<=20;k++){
  let a=m(k*inv(37));while(!m(1+a*a))a=m(a+1);
  const d=inv(m(1+a*a)),ct=m((1-a*a)*d),st=m(2*a*d);
  const ez=plus(scale(ct,sm),sp),iz=plus(sm,scale(ct,sp));
  let KH=zeros(4),h=0,qt=0;
  // A whole parity orbit of arbitrary exact real Fourier momenta.
  for(let b=0;b<16;b++){
   const sx=[0,1,2,3].map(j=>m((b>>j&1?-1:1)*(j===0?st:k+2*j)));
   const A=m(3+k),z=m(ii*(k+7)),dn=m(A*A+sx.reduce((a,b)=>a+b*b,0)-z*z);
   if(!dn)continue;
   const gu=scale(inv(dn),plus(plus(scale(A,U),scale(z,ga5)),sx.reduce((r,x,j)=>plus(r,scale(-ii*x,g[j])),zeros(4))));
   const ep=m(ct+ii*sx[0]),ip=m(ct-ii*sx[0]);
   KH=plus(KH,prod(prod(plus(scale(ep,sm),sp),gu),plus(sm,scale(ip,sp))));
   h=m(h+m(A*ct-sx[0]*sx[0])*inv(dn));qt=m(qt+z*inv(dn));
  }
  same(KH,plus(scale(h,U),scale(qt,ga5)),"true AP endpoint Fourier compression algebra");
  const rotor=m(ct+ii*st),rr=m(rotor*rotor),ri=inv(rr), bb=m(2-rr-ri);
  for(const rc of [rr,ri]){
   const B=plus(scale(1-rc,sm),scale(1-inv(rc),sp));
   const Delta=m(1+bb*m(h+h*h-qt*qt));
   sym(det(plus(U,prod(KH,B))),pow(Delta,2),"two-spin charged compression determinant");
  }
  // Local skew support congruence; fixtures are not full-size spectral samples.
  let seed=(0x12345611+99117*k)>>>0;const rand=()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return (seed>>>10)%p;};
  const as=(n)=>{const A=Array.from({length:n},()=>Array.from({length:n},rand));return minus(A,adjt(A));};
  const M=as(8), B=as(4), X=Array.from({length:8},()=>Array.from({length:4},rand)),Mi=inverse(M);
  if(!Mi){skips++;continue;}
  const W=prod(prod(adjt(X),Mi),X), U4=I(4), F=W.map((r,i)=>r.concat(U4[i])).concat(scale(-1,U4).map((r,i)=>r.concat(B[i])));
  sym(pf(plus(M,prod(prod(X,B),adjt(X)))),m(pf(M)*pf(F)),"true signed support Pf, k=4 parity factor positive");
 }
}
console.log(checks+" exact Majorana pseudoscalar, true Fourier compression, charged determinant and oriented support Pf assertions passed; "+skips+" singular modular skips.");
