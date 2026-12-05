const mat=n=>Array.from({length:n},()=>Array(n).fill(0n));
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,x,k)=>s+x*B[k][j],0n)));
const eq=(A,B)=>A.every((r,i)=>r.every((x,j)=>x===B[i][j]));
const pf=A=>{if(!A.length)return 1n;let v=0n;for(let j=1;j<A.length;j++){const a=A.map((_,i)=>i).filter(i=>i!==0&&i!==j);v+=(j%2?1n:-1n)*A[0][j]*pf(a.map(i=>a.map(k=>A[i][k])));}return v;};
const form=(u,Q,v)=>mul(mul([u],Q),v.map(x=>[x]))[0][0];
const vec=(n,e)=>Array.from({length:n},(_,j)=>j===e?1n:0n);
const J4=[[0n,0n,1n,0n],[0n,0n,0n,1n],[-1n,0n,0n,0n],[0n,-1n,0n,0n]];
const A2=[[1n,0n,0n,1n],[0n,1n,-1n,0n],[0n,-1n,1n,0n],[1n,0n,0n,1n]];
if(!eq(mul(A2,A2),A2.map(r=>r.map(x=>2n*x)))||!eq(mul(A2,J4),mul(J4,A2)))throw Error('projection or quaternionic');
const J=mat(8);for(let i=0;i<4;i++)for(let j=0;j<4;j++)J[i][j]=J[i+4][j+4]=J4[i][j];
const JG=J.map((r,i)=>r.map(x=>i<4?x:-x));
let n=2;
for(let l=1n;l<=32n;l++){
 const K2=mat(8);for(let i=0;i<4;i++)for(let j=0;j<4;j++){K2[i][j+4]=l*A2[i][j];K2[j+4][i]=-l*A2[i][j];}
 for(let i=0;i<8;i++)K2[i][i]=2n;
 const Q2=mul(K2,JG);
 for(let v=0;v<4;v++)for(let w=4;w<8;w++){
  const V=vec(8,v), W=vec(8,w), jd=x=>mul(J,x.map(a=>[a])).map(r=>r[0]), f=[V,W,jd(V),jd(W)];
  const p=pf(f.map(x=>f.map(y=>form(x,Q2,y)))), q=form(V,Q2,W);
  if(p<q*q+4n)throw Error('physical four-row dominance');n++;
 }
 const k=[0,1,4,5], P4=pf(k.map(i=>k.map(j=>Q2[i][j])));
 if(P4!==-l*l)throw Error('balanced four-row obstruction coefficient');n++;
 if(l>=5n&&l**4n<=16n*(1n+l*l))throw Error('counterexample threshold');n++;
}
console.log(n);
