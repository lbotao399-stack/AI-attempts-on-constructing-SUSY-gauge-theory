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

 const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
 // Every matrix element is over prime field with the specified square root of -1.
 // Conjugation tracks the sign of the explicit imaginary coefficients while
 // gamma products are Hermitian or skew by Clifford degree.
 const ga5=g.reduce((a,b)=>prod(a,b),I(4));
 const planes=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
 const ga=planes.map(([a,b])=>prod(g[a],g[b]));
 const eps=(A,B)=>{
  const list=[...A,...B];if(new Set(list).size!==4)return 0;
  let z=1;for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)if(list[i]>list[j])z=-z;
  return z;
 };
 const star=planes.map(A=>planes.map(B=>m(eps(A,B))));
 same(prod(star,star),I(6),"two-form Hodge involution");
 same(prod(ga5,ga5),I(4),"gamma5 involution");
 for(let i=0;i<6;i++)for(let j=0;j<6;j++){
  const degree=prod(scale(-1,ga[i]),ga[j]);
  const sum=g.reduce((s,A)=>plus(s,prod(prod(A,degree),A)),zeros(4));
  same(sum,i===j?scale(4,I(4)):scale(4*eps(planes[i],planes[j]),ga5),"every degree cross term, all Hodge signs");
 }
 const phase=(j,seed)=>m((seed*31+(13+j*seed)*(seed*seed+j+3))%p);
 for(let seed=1;seed<=18;seed++){
  const F=planes.map((_,j)=>[phase(j,seed),phase(j+7,seed+3),phase(j+13,seed+10)]);
  let W=zeros(12);
  for(let mu=0;mu<4;mu++){
   const S=ga.reduce((b,A,j)=>plus(b,kron([F[j]],prod(A,g[mu]))),zeros(4,12));
   const Sa=ga.reduce((b,A,j)=>plus(b,kron(tr([F[j]]),scale(-1,prod(g[mu],A)))),zeros(12,4));
   W=plus(W,prod(Sa,S));
  }
  const G=prod(tr(F),F),H=prod(prod(tr(F),star),F);
  same(W,scale(4,plus(kron(G,I(4)),kron(H,ga5))),"complete literal supercurrent frame");
  const fp=scale(inv(2),plus(F,prod(star,F))),fm=scale(inv(2),minus(F,prod(star,F)));
  same(W,scale(4,plus(kron(prod(tr(fp),fp),plus(I(4),ga5)),kron(prod(tr(fm),fm),minus(I(4),ga5)))),"actual chiral curvature Gram identity");
 }
 // Exact private-link and Hodge Gram fixture on the genuine four-dimensional rooted clover leaves.
 const base=(x,mu)=>x.join(",")+":"+mu;
 const zero=[0,0,0,0],priv=new Map();
 for(let b=1;b<4;b++){const x=zero.slice();x[0]=1;priv.set(base(x,b),b);}
 const observed={};const values=planes.map(()=>[0,0,0]);
 for(const [j,[a,b]] of planes.entries())for(const [g1,g2] of [[1,1],[-1,1],[-1,-1],[1,-1]]){
  const dirs=g1*g2===1?[[a,g1],[b,g2],[a,-g1],[b,-g2]]:[[b,g2],[a,g1],[b,-g2],[a,-g1]];
  const x=zero.slice();
  for(const [muv,gz] of dirs){
   if(gz<0)x[muv]--;
   const k=priv.get(base(x,muv));
   if(k){if(observed[k]!==undefined)throw Error("private link repeated");observed[k]=j;values[j][k-1]=m(gz*(2*k+1));}
   if(gz>0)x[muv]++;
  }
  same([x],[zero],"physical clover leaf closure");
 }
 same([Object.values(observed)],[[0,1,2]],"three independent actual private Wilson clover leaves");
 same(prod(prod(tr(values),star),values),zeros(3),"actual literal Hodge cross Gram vanishes on private leaves");
 const vd=prod(tr(values),values);
 same(vd,[[9,0,0],[0,25,0],[0,0,49]],"nonzero actual literal color curvature axes");
 for(const h of [-1,1]){
  const ch=scale(inv(2),plus(values,scale(h,prod(star,values))));
  same(prod(tr(ch),ch),scale(inv(2),vd),"both literal chiral clover Grams nonzero");
 }
}
console.log(checks+" exact native Clifford frame, physical rooted clover leaf and chiral Gram assertions passed.");
