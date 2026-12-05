const P=(t,T)=>t<T/2;
const shift=(t,a,T)=>a===0?t+1<T?[t+1,1n]:[0,-1n]:t>0?[t-1,1n]:[T-1,-1n];
const mat=n=>Array.from({length:n},()=>Array(n).fill(0n));
const trans=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const mul=(A,B)=>{const C=mat(A.length);for(let i=0;i<A.length;i++)for(let k=0;k<A.length;k++)if(A[i][k])for(let j=0;j<A.length;j++)C[i][j]+=A[i][k]*B[k][j];return C;};
const plus=(A,B)=>A.map((r,i)=>r.map((x,j)=>x+B[i][j]));
let checks=0;
for(const T of [4,6,8,10])for(let seed=0;seed<12;seed++){
 const d=2*T, A=mat(d),Y=mat(d);
 for(let t=0;t<T;t++)for(let a=0;a<2;a++){
  const [j,s]=shift(t,a,T);A[2*t+a][2*j+a]=s;
  if(P(t,T))for(let b=0;b<2;b++)Y[2*t+a][2*t+b]=BigInt((3*t+5*a+7*b+seed)%5-2);
 }
 const X=plus(A,Y), S=mul(trans(X),X);
 let F=X;
 for(let k=0;k<7;k++){
  for(let i=0;i<d;i++)if(!P(Math.floor(i/2),T))for(let j=0;j<d;j++){
   const p=P(Math.floor(j/2),T), hasRow=A[i].some((x,idx)=>x!==0n&&P(Math.floor(idx/2),T)),
         hasCol=A.some((r,idx)=>r[j]!==0n&&P(Math.floor(idx/2),T));
   if(p&&!hasRow&&F[i][j]!==0n)throw Error('cross rank');
   if(!p&&(!hasRow||!hasCol)&&F[i][j]!==A[i][j])throw Error('same-half free unperturbed');
   checks++;
  }
  F=mul(F,S);
 }
}
console.log(checks);