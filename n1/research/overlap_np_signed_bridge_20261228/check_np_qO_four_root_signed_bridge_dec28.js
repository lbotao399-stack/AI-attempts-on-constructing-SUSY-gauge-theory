// Deterministic exact Gaussian-integer free four-root rank fixture.
// No overlapping field or interacting gauge integral is evaluated.
const I=[0n,1n], nI=[0n,-1n], Z=[0n,0n], P=[1n,0n], N=[-1n,0n];
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]], mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
const A=[[Z,P,I,nI,P,Z],[I,Z,Z,Z,Z,nI],[Z,P,nI,I,P,Z]];
const B=[[Z,N,I,I,P,Z],[nI,Z,Z,Z,Z,nI],[Z,N,nI,nI,P,Z]];
const D=[P,P,N,P,N,N];
const C=(x,y)=>x.map(row=>y.map(col=>row.reduce((s,a,k)=>add(s,mul(mul(a,D[k]),col[k])),Z)));
const expect=(x,e)=>{if(x.some((r,i)=>r.some((a,j)=>a[1]!==0n||a[0]!==e[i][j])))throw Error("fixture failed")};
const M=[[0n,0n,-4n],[0n,2n,0n],[-4n,0n,0n]], Z3=[[0n,0n,0n],[0n,0n,0n],[0n,0n,0n]];
expect(C(A,B),M);expect(C(A,A),Z3);expect(C(B,B),Z3);
const det=a=>{if(a.length===1)return a[0][0];return a[0].reduce((s,x,j)=>s+(j%2?-1n:1n)*x*det(a.slice(1).map(r=>r.filter((_,i)=>i!==j))),0n)};
const pairs=[[0,0],[0,1],[0,2],[1,1],[1,2],[2,2]];
// W is a symmetric coefficient matrix; map it to M^T W M.
const S=pairs.map(([u,v])=>pairs.map(([i,j])=>M[i][u]*M[j][v]+(i===j?0n:M[j][u]*M[i][v])));
const detM=det(M),detS=det(S);if(detM!==-32n||detS!==detM**4n)throw Error("rank failed");
console.log("cross-determinant",String(detM),"symmetric-reader determinant",String(detS));
console.log("same-handed projected curvature zero; symmetric reader full 6-dimensional rank PASS");
