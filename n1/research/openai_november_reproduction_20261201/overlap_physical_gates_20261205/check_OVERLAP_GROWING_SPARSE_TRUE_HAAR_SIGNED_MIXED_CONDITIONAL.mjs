let n=0;function ck(x){if(!x)throw Error("check "+n);n++}
const sub=A=>A.slice(1);
const det=A=>A.length===0?1n:A[0].reduce((s,v,j)=>s+v*(j%2?-1n:1n)*det(sub(A).map(r=>r.filter((_,k)=>k!==j))),0n);
const E=A=>A.map((r,i)=>r.map((v,j)=>v+(i===j?1n:0n)));
const M=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,v,k)=>s+v*B[k][j],0n)));
for(let s=1n;s<=240n;s++){
 const A=Array.from({length:5},(_,i)=>Array.from({length:3},(_,j)=>(s+BigInt(7*i+5*j+13*i*j))%19n-9n));
 const B=Array.from({length:3},(_,i)=>Array.from({length:5},(_,j)=>(3n*s+BigInt(3*i+11*j+2*i*j))%23n-11n));
 ck(det(E(M(A,B)))===det(E(M(B,A))));
 let g=Array.from({length:8},(_,i)=>1n+(s*BigInt(i+1))%7n), h=Array.from({length:8},(_,i)=>(s+BigInt(3*i))%5n);
 let sum=0n;
 for(let q=1;q<256;q++)sum+=g.reduce((r,x,i)=>r*((q>>i)&1?h[i]:x),1n);
 ck(sum===g.reduce((r,x,i)=>r*(x+h[i]),1n)-g.reduce((r,x)=>r*x,1n));
}
if(typeof console!=="undefined")console.log(n+" exact identities");n
