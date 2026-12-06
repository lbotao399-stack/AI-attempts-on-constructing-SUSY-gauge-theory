import assert from 'node:assert/strict';
const p=101,I=10; // I^2=-1 mod 101
const mod=x=>(x%p+p)%p;
const id=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
const mul=(A,B)=>A.map(a=>B[0].map((_,j)=>mod(a.reduce((s,x,k)=>s+x*B[k][j],0))));
const kron=(A,B)=>A.flatMap(a=>B.map(b=>a.flatMap(x=>b.map(y=>mod(x*y)))));
const tr=A=>mod(A.reduce((s,x,i)=>s+x[i],0));
const s1=[[0,1],[1,0]],s2=[[0,-I],[I,0]],s3=[[1,0],[0,-1]];
const g=[kron(s1,id(2)),kron(s2,id(2)),kron(s3,s1),kron(s3,s2)];
const cross=(a,i,j)=>(a-i)*(i-j)*(j-a)/2;
const L=Array.from({length:3},(_,a)=>Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>cross(a,j,i))));
const pairs=g.flatMap((_,i)=>g.slice(i+1).map((_,j)=>[i,i+1+j]));
const B=pairs.flatMap(([i,j])=>L.map(A=>kron(mul(g[i],g[j]),A)));
let n=0;
for(let i=0;i<18;i++)for(let j=0;j<18;j++){assert.equal(tr(mul(B[i],B[j])),8*+(i===j));n++;}
let G=g.reduce((a,b)=>mul(a,b),id(4));
for(const b of B){assert.deepEqual(mul(kron(G,id(3)),b),mul(b,kron(G,id(3))));n++;}
for(let axis=0;axis<4;axis++){
  const Q=kron(mul(G,g[axis]),id(3));
  // Q^2=-1 and Q induces the one-coordinate reflection on odd Clifford generators.
  for(let k=0;k<6;k++)for(let a=0;a<3;a++){
    const b=B[3*k+a], [i,j]=pairs[k], sig=(i===axis||j===axis)?-1:1;
    assert.deepEqual(mul(mul(Q,b),Q),b.map(row=>row.map(x=>mod(-sig*x))));n++;
  }
}
for(let k=1;k<=128;k++){
  const f=B.map((_,i)=>mod(k*i*i+37*i-k*k));
  const M=Array.from({length:12},(_,i)=>Array.from({length:12},(_,j)=>mod(k*(i+j)*(i+j)+i*j+7*k)));
  const H=M.map((row,i)=>row.map((_,j)=>mod(B.reduce((s,b,a)=>s+f[a]*b[i][j],0))));
  assert.equal(tr(mul(H,M)),mod(B.reduce((s,b,a)=>s+f[a]*tr(mul(b,M)),0)));n++;
}
console.log(n+' exact modular identities');
