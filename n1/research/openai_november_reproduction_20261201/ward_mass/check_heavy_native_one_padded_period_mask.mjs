const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n);
const tr=A=>A[0].map((_,i)=>A.map(v=>v[i]));
const mat=(n,m,f)=>Array.from({length:n},(_,i)=>Array.from({length:m},(_,j)=>f(i,j)));
const sub=(A,B)=>mat(A.length,A[0].length,(i,j)=>A[i][j]-B[i][j]);
const scale=(A,a)=>A.map(v=>v.map(x=>x*a));
const prod=(A,B)=>{const C=tr(B);return mat(A.length,C.length,(i,j)=>dot(A[i],C[j]));};
const det=A=>A.length===0?1n:A[0].reduce((s,x,j)=>s+(j%2?-1n:1n)*x*det(A.slice(1).map(row=>row.filter((_,i)=>i!==j))),0n);
const gram=(X,Y)=>prod(tr(X),Y);
function nonneg(A){
 let n=A.length;for(let m=1;m<(1<<n);m++){
  const is=[...Array(n).keys()].filter(i=>(m>>i)&1);
  if(det(is.map(i=>is.map(j=>A[i][j])))<0n)throw Error("non-PSD Gram");
 }
}
let seed=82151, count=0;
const rnd=()=>((seed=(Math.imul(1664525,seed)+1013904223)>>>0)>>>12);
for(let n=0;n<4096;n++){
 const V=mat(3,2,()=>BigInt(rnd()%11)-5n), H=mat(3,1,()=>BigInt(rnd()%9)).flat();
 const W=V.map((r,i)=>r.map(y=>H[i]*y)), vec=mat(3,1,()=>BigInt(1+rnd()%11)).flat();
 const A=V.map((r,i)=>r.map(x=>8n*x).concat(W[i]));
 const U=dot(vec,vec), E=mat(3,3,(i,j)=>vec[i]*vec[j]);
 const S=gram(A,A), K=gram(A,prod(E,A));
 const B=gram(W,W), C=scale(gram(W,V),8n), G=scale(gram(V,V),64n);
 nonneg(sub(C,B)); nonneg(S); nonneg(K); nonneg(sub(scale(S,U),K));
 nonneg(sub(G,B));count+=5;
}
// Scalar exact extremal outputs. Use v=(u,s), w=(u,0) and the
// projection onto the first coordinate for the attenuating filter.
for(let k=1n;k<64n;k++)for(let j=1n;j<64n;j++){
 const a=4096n-k*k,b=128n*k,q=4096n+k*k; // (a,b)/q unit
 const x=4096n-j*j,y=128n*j,r=4096n+j*j; // e=(x/r)^2
 const v=[a,b],w=[a,0n],G=dot(v,v),B=dot(w,w);
 if(dot(w,v)!==B||G!==q*q||B!==a*a)throw Error("filter witness");
 for(const sign of [-1n,1n]){
  const E=mat(2,2,(i,j)=>[x,sign*y][i]*[x,sign*y][j]);
  const Ev=prod(E,v.map(x=>[x])).flat();
  const J=dot(v,Ev), extremal=(a*x+sign*b*y)**2n;
  if(J!==extremal||prod(E,w.map(x=>[x])).flat()[0]*a!==x*x*B)throw Error("rank-one mask witness");
  const other=(b*x-sign*a*y)**2n;
  if(J+other!==G*r*r)throw Error("complement");
  count+=3;
 }
 count++;
}
console.log(count+" exact noncommutative Gram and sharp scalar-effect comparisons");
