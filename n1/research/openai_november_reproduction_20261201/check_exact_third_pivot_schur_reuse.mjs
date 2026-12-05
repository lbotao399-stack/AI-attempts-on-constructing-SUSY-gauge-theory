// Exact signed source/denominator Schur reuse, including singular spectator blocks.
const z=0n,o=1n,nr=3,nz=3,nr2=2;
const id=n=>Array.from({length:n},(_,i)=>i);
const mt=(i,j,f)=>id(i).map(r=>id(j).map(c=>BigInt(f(r,c))));
const I=n=>mt(n,n,(i,j)=>i===j?o:z);
const sum=a=>a.reduce((p,k)=>p+k,z);
const plus=(A,B)=>mt(A.length,A[0].length,(i,j)=>A[i][j]+B[i][j]);
const neg=A=>A.map(r=>r.map(v=>-v)),minus=(A,B)=>plus(A,neg(B));
const mul=(A,B)=>mt(A.length,B[0].length,(i,j)=>sum(A[i].map((v,k)=>v*B[k][j])));
const same=(A,B)=>A.every((r,i)=>r.every((v,j)=>v===B[i][j]));
const minor=(A,i,j)=>A.filter((_,r)=>r!==i).map(r=>r.filter((_,c)=>c!==j));
function det(A){if(!A.length)return o;return sum(A[0].map((v,j)=>v*(j%2?-o:o)*det(minor(A,0,j))));}
const adj=A=>mt(A.length,A.length,(i,j)=>(i+j)%2?-det(minor(A,j,i)):det(minor(A,j,i)));
const block=(A,B,C,D)=>A.map((r,i)=>r.concat(B[i])).concat(C.map((r,i)=>r.concat(D[i])));
let checks=0,singular=0;
for(let a=1;a<=176;a++){
 const pattern=(i,j,k)=>((i*13+j*7+a*k+i*j*a)%5)-2;
 const A=mt(nr,nr,(i,j)=>i===j?o:i<j?pattern(i,j,1):z), inv=adj(A);
 const G=mt(nr,nz,(i,j)=>pattern(i,j,3)), C=mt(nz,nr,(i,j)=>pattern(i,j,4));
 const U=a%3===0?mt(nz,nr2,(i,j)=>i===j?o:z):mt(nz,nr2,(i,j)=>pattern(i,j,1)), V=a%3===0?mt(nr2,nz,(i,j)=>i===j?o:z):mt(nr2,nz,(i,j)=>pattern(i,j,2));
 const D=a%3===0?I(nr2):mt(nr2,nr2,(i,j)=>pattern(i,j,2));
 const H=mt(nz,nz,(i,j)=>a%3===0?(i===0&&j===0?-o:z):pattern(i,j,5));
 const Gz=plus(H,mul(C,mul(inv,G))),d=mul(mul(U,D),V),S=plus(I(nz),mul(H,d)),s=plus(I(nr2),mul(mul(mul(V,H),U),D));
 const M=block(A,mul(G,d),C,plus(I(nz),mul(Gz,d)));
 if(det(S)===0n)singular++;
 if(det(M)!==det(A)*det(S)||det(S)!==det(s))throw Error("signed vacuum determinant");checks+=2;
 if(!same(mul(d,adj(S)),mul(mul(mul(U,D),adj(s)),V)))throw Error("spin-compressed adjugate");checks++;
 for(let k=0;k<4;k++){
  const ja=mt(nr,1,(i,j)=>pattern(i,k+k,6)),jz=mt(nz,1,(i,j)=>pattern(i,k+k,7));
  const la=mt(1,nr,(i,j)=>pattern(k+k,j,2)),lz=mt(1,nz,(i,j)=>pattern(k+k,j,3));
  const u=mul(inv,ja),jj=minus(jz,mul(C,u)),lx=minus(lz,mul(la,mul(inv,G)));
  const raw=mul(mul([la[0].concat(mul(lz,d)[0])],adj(M)),ja.concat(jz))[0][0];
  const low=det(A)*(det(S)*mul(la,u)[0][0]+mul(mul(mul(lx,d),adj(S)),jj)[0][0]);
  if(raw!==low)throw Error("signed marked raw Schur contact");checks++;
 }
}
console.log({checks,singularCases:singular});
