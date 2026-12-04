function pow(a,n){return a**BigInt(n)}
let ncheck=0;
for(let N=3;N<=57;N+=3) for(let a=1n;a<=19n;a++){
 const b=a+2n+BigInt(N%5), un=(t)=>pow(a,t)*pow(b,N-t)+pow(a,N-t)*pow(b,t);
 for(let t=0;t<N;t++){
  const lhs=(b*b+a*a)*un(t)-a*b*(un((t+N-1)%N)+un((t+1)%N));
  const rhs=t===0?(b*b-a*a)*(pow(b,N)-pow(a,N)):0n;
  if(lhs!==rhs)throw Error("periodic kernel recurrence");
  ncheck++;
 }
}
console.log(ncheck+" exact periodic AP recurrence checks passed");
