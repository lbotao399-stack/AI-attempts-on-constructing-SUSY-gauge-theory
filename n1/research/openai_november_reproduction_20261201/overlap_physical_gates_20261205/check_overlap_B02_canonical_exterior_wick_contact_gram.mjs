const bit=i=>1<<i, bits=(m,d)=>Array.from({length:d},(_,j)=>j).filter(j=>m&bit(j));
function pf(A){if(!A.length)return 1n;let z=0n;for(let j=1;j<A.length;j++){let t=A.map((_,i)=>i).filter(i=>i!==0&&i!==j);z+=(j%2?1n:-1n)*A[0][j]*pf(t.map(i=>t.map(k=>A[i][k])));}return z;}
function det(A){if(!A.length)return 1n;let z=0n;for(let j=0;j<A.length;j++)z+=(j%2?-1n:1n)*A[0][j]*det(A.slice(1).map(r=>r.filter((_,i)=>i!==j)));return z;}
function expCon(A,m,phase,d){let out=new Map([[m,1n]]),cur=new Map([[m,1n]]),p=1n;
for(let k=1;k<=d/2;k++){p*=BigInt(k);let nxt=new Map();
for(const [q,w] of cur){const b=bits(q,d);for(let i=0;i<b.length;i++)for(let j=i+1;j<b.length;j++){
let r=q^bit(b[i])^bit(b[j]),s=(i+j)%2?1n:-1n;nxt.set(r,(nxt.get(r)||0n)+phase*s*A[b[i]][b[j]]*w);}}
for(const [r,w] of nxt){if(w%p)throw Error('factorial');out.set(r,(out.get(r)||0n)+w/p);}cur=nxt;}return out;}
const d=4, q=1<<d;let tests=0;
for(let s=0;s<24;s++){
 const A=Array.from({length:2*d},(_,i)=>Array.from({length:2*d},(_,j)=>i<j?BigInt(((i+3)*(j+7)+s*3+i*s)%13-6):0n)); 
 for(let i=0;i<2*d;i++)for(let j=0;j<i;j++)A[i][j]=-A[j][i];
 const a=A.slice(0,d).map(r=>r.slice(0,d)), b=A.slice(d).map(r=>r.slice(d)), h=A.slice(0,d).map(r=>r.slice(d));
 for(let m=0;m<q;m++)for(let n=0;n<q;n++){
 const im=bits(m,d),in0=bits(n,d);if((im.length+in0.length)%2)continue;
 const mix=im.concat(in0.map(x=>x+d)), f=im.length*(im.length-1)/2;
 const target=(f%2?-1n:1n)*pf(mix.map(i=>mix.map(j=>A[i][j])));
 const L=expCon(a,m,-1n,d),R=expCon(b,n,1n,d);let sum=0n;
 for(const [p,u] of L)for(const [r,v]of R){const l=bits(p,d),j=bits(r,d);if(l.length===j.length)sum+=u*v*det(l.map(i=>j.map(k=>h[i][k])));}
 if(sum!==target)throw Error('ordered Wick factorization');
 tests++;
 }}
if(3n*24n*41n>=2n*1559n)throw Error('strict perturbation bound');
console.log(tests+1);