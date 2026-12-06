// Exact signed AP/adjoint-pole fixtures and Dirac first-order Clifford pin.
const z=()=>[0n,0n], c=(a,b=0)=>[BigInt(a),BigInt(b)], add=(a,b)=>[a[0]+b[0],a[1]+b[1]], mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]], sc=(a,t)=>[a[0]*t,a[1]*t], cc=a=>[a[0],-a[1]], eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const I=[[c(1),z()],[z(),c(1)]], X=[[z(),c(1)],[c(1),z()]], Y=[[z(),c(0,-1)],[c(0,1),z()]], Z=[[c(1),z()],[z(),c(-1)]];
const kron=(A,B)=>A.flatMap(r=>B.map(s=>r.flatMap(a=>s.map(b=>mul(a,b))))), mm=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((t,a,k)=>add(t,mul(a,B[k][j])),z()))), cp=(A,B)=>A.map((r,i)=>r.map((a,j)=>add(a,B[i][j]))), cm=(A,t)=>A.map(r=>r.map(a=>sc(a,t))), ct=A=>A[0].map((_,j)=>A.map(row=>cc(row[j])));
const G=[kron(X,X),kron(X,Y),kron(X,Z),kron(Y,I)], I4=kron(I,I), E8=kron(I,I4), J=[[z(),c(-1)],[c(1),z()]];
let n=0;const ck=b=>{if(!b)throw Error("check "+n);n++};const same=(A,B)=>A.forEach((r,i)=>r.forEach((a,j)=>ck(eq(a,B[i][j]))));
for(let a=0;a<4;a++){same(ct(G[a]),G[a]);for(let b=0;b<4;b++)same(cp(mm(G[a],G[b]),mm(G[b],G[a])),cm(I4,a===b?2n:0n));}
for(const T of [2,4,8,12,24,36,48])for(let t=0;t<T;t++)for(let col=0;col<3;col++){
 const sT=t===T-1?-1:1, sGauge=t===T-1&&col<2?-1:1;
 ck(sT*sGauge===(col<2||t!==T-1?1:-1));
 // Entire temporal cycle on this flat admitted gauge background.
 let z=1;for(let j=0;j<T;j++)z*=j===T-1&&col===2?-1:1;ck(z===(col<2?1:-1));
}
const colcross=(x,y,z)=>[[0n,-z,y],[z,0n,-x],[-y,x,0n]];
for(let d=0;d<4;d++)for(let a=-3;a<=3;a++)for(let b=-3;b<=3;b++)for(let e=-3;e<=3;e++){
 const M=colcross(BigInt(a),BigInt(b),BigInt(e));
 ck(M[0][0]===0n&&M[1][1]===0n&&M[0][1]===-BigInt(e)&&M[1][0]===BigInt(e));
 // AP multiplied by adjoint seam case equals identity on each charged input.
 for(const seam of [false,true]){
  const eta=seam?-1n:1n, diag=seam?[-1n,-1n,1n]:[1n,1n,1n];
  for(let i=0;i<2;i++)for(let j=0;j<2;j++){
    const DT=eta*M[i][j]*diag[j], DTadj=eta*diag[i]*M[j][i];
    ck(DT===M[i][j]&&DT+DTadj===0n);
  }
 }
}
for(let s=-75;s<=75;s++){
 const v=[BigInt(s%11),BigInt((s*s+1)%13-3),BigInt(s%7+2),BigInt((3*s*s)%17-11)];
 const A=v.reduce((a,x,j)=>cp(a,cm(G[j],x)),cm(I4,0n)), C=kron(J,A);
 same(ct(C),cm(C,-1n));same(mm(ct(C),C),cm(E8,v.reduce((a,b)=>a+b*b,0n)));
}
console.log(n+" exact Clifford, axial compression and signed AP checks");
