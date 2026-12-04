import assert from 'node:assert/strict';
const det = A => {
  if (!A.length) return 1n;
  const B=A.map(r=>r.slice()); let p=1n, s=1n;
  for(let i=0;i<B.length-1;i++){
    if(!B[i][i]){const j=B.findIndex((r,k)=>k>i&&r[i]);if(j<0)return 0n;[B[j],B[i]]=[B[i],B[j]];s=-s;}
    let q=B[i][i];for(let j=i+1;j<B.length;j++)for(let k=i+1;k<B.length;k++){const u=q*B[j][k]-B[j][i]*B[i][k]; assert.equal(u%p,0n); B[j][k]=u/p;} p=q;
  } return s*B.at(-1).at(-1);
};
const minor=(A,i,j)=>A.filter((_,k)=>k!==i).map(r=>r.filter((_,k)=>k!==j));
const adj=(A)=>A.map((r,i)=>r.map((_,j)=>((i+j)%2?-1n:1n)*det(minor(A,j,i))));
let checks=0;
for(let n=6;n<=18;n++)for(let sign of [1n,-1n])for(let k=1;k<4;k++){
  const A=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?BigInt(8+(i*k)%3):j===i+1?1n:i===j+1?sign:0n));
  const da=det(A), aa=adj(A);
  for(let r=2;r<=n-2;r++){
    const B=A.slice(0,r+1).map(v=>v.slice(0,r+1));const db=det(B), bb=adj(B);
    for(let i=0;i<r;i++) for(let j=0;j<r;j++) {
      assert.equal(aa[i][j]*db-bb[i][j]*da,-bb[i][r]*A[r][r+1]*aa[r+1][j]); checks++;
    }
    const lhs=aa[0][0]*db-bb[0][0]*da;
    assert.ok((lhs<0n?-lhs:lhs)*4n**BigInt(r+1)<=da*db);checks++;
    for(let m=-2n;m<=3n;m++){
      const Ap=A.map(row=>row.slice()),Bp=B.map(row=>row.slice());Ap[0][0]+=m;Bp[0][0]+=m;
      assert.equal(det(Ap)*db-det(Bp)*da,m*lhs);checks++;
    }
  }
}
for(let a=1n;a<=5n;a++) for(let b=1n;b<=5n;b++){
 const z=a+3n+b+2n, x=[2n,7n], y=[3n,11n], w=[[a,3n],[b,2n]];
 let sx=0n,sy=0n,sxy=0n;
 for(let i=0;i<2;i++)for(let j=0;j<2;j++){sx+=x[i]*w[i][j];sy+=y[j]*w[i][j];sxy+=x[i]*y[j]*w[i][j];}
 const cov=z*sxy-sx*sy;
 const pair=(a*2n-3n*b)*(x[1]-x[0])*(y[1]-y[0]); assert.equal(cov,pair);checks++;
}
console.log(checks);
