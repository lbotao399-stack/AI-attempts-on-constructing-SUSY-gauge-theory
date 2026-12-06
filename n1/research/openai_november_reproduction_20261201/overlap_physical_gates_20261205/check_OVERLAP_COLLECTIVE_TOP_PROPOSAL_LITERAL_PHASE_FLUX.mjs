let n=0;const ok=x=>{if(!x)throw Error("exact "+n);++n;};
for(let a=1n;a<=19n;a++)for(let b=1n;b<=23n;b++)for(let c=0n;c<=11n;c++){
 const J=[a*a,-b*b,c*c,0n],A=[a,b,c,0n],F=[a,-b,c,0n];
 // Pick exact symmetric nonnegative native-flow weights; row sums
 // determine stationary ν. All quantities use unnormalized sums.
 const Q=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>1n+(a*BigInt(i+j+1)+b*BigInt(i*j+2)+c*BigInt((i-j)**2))%23n));
 let H=0n,L=0n,W=0n,D=0n,AA=0n,FF=0n;
 for(let i=0;i<4;i++)for(let j=0;j<4;j++){
  const w=Q[i][j];H+=w*A[i]*A[i];AA+=w*A[i]*A[j];FF+=w*F[i]*F[j];
  if(J[i]*J[j]<0n){W+=w*A[i]*A[j];L+=w*(A[i]<A[j]?A[i]*A[i]:A[j]*A[j]);}
 }
 ok(AA-FF===2n*W);ok(L<=W);ok(W*W<=L*(2n*H-L));ok(2n*H*L>=W*W);
}
for(let a=2n;a<=19n;a++)for(let b=1n;b<a;b++)for(let i=1n;i<=23n;i++){
  // Spectral telescoping form for a rational relaxation eigenvalue.
  ok(a**i-b**i<=i*a**(i-1n)*(a-b));
}
for(let a=2n;a<=29n;a++)for(let b=1n;b<a;b++){
  // Y=c² and Y+t=(a²+b²)² are an exact Pythagorean choice.
  const c=2n*a*b,d=a*a+b*b,t=(a*a-b*b)**2n;
  const amp=(c*d-c*c)**2n;
  ok(amp<=c*c*d*d);ok(amp*c*c<=t*t*d*d);
}
console.log(n+" exact collective acceptance, signed correlation and regularized-amplitude checks");
