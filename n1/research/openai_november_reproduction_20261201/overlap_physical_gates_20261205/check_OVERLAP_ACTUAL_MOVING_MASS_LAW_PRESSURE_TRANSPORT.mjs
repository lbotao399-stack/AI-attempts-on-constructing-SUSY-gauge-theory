const mul=(P,Q)=>{const T=Array(P.length+Q.length-1).fill(0n);for(let i=0;i<P.length;i++)for(let j=0;j<Q.length;j++)T[i+j]+=P[i]*Q[j];return T;};
const D=384n,K=7;
const E=(P,n)=>{let s=0n;for(let i=0;i<P.length;i++)s+=P[i]*n**BigInt(i)*D**BigInt(K-i);return s;};
const S=A=>A.reduce((s,x)=>s+x,0n);
let count=0;
const check=b=>{if(!b)throw Error('exact check '+count);++count;};
const abs=x=>x<0n?-x:x;
for(let h=0n;h<=13n;h++)for(let u=0n;u<=10n;u++)for(let v=1n;v<=9n;v++){
 // c=(h_complex-1)/(h_complex+1), with Re h_complex >=0.
 for(const [r,i] of [[h,0n],[u,v],[u,-v]]){
   const den=(r+1n)**2n+i*i, cr=(r*r+i*i-1n), ci=2n*i;
   check(cr*cr+ci*ci<=den*den);
   check((den+cr)*(den-cr)-ci*ci===r*((den-cr)**2n+ci*ci));
 }
 const F=[mul([h,1n],[u*u+v*v,2n*u,1n]),mul([1n,1n],[0n,1n]),mul([h+1n,1n],mul([u*u+(v+1n)**2n,2n*u,1n],[1n,1n]))];
 check(F.every(P=>P.every(x=>x>=0n)));
 // At a=2^(-k-2), b=2^(-k-1), c=2^(-k), the exact log chord
 // estimate is (Z_c Z_a/Z_b^2)^k <= Z_1/Z_0.
 const Z=n=>S(F.map(P=>E(P,n)));
 for(let k=1n;k<=5n;k++){
   const a=D/2n**(k+2n),b=2n*a,c=2n*b;
   check((Z(c)*Z(a))**k*Z(0n)<=(Z(b)**2n)**k*Z(D));
 }
 for(let r=2n;r<=3n;r++)for(let a=1n;a<=4n;a++){
   const b=a*r*r,c=a*r**4n,g=a*r;
   const T=F.map(P=>E(P,a)),U=F.map(P=>E(P,b)),V=F.map(P=>E(P,c)),G=F.map(P=>E(P,g));
   let A=S(T),B=S(U),C=S(V);
   for(let i=0;i<3;i++){check(U[i]**2n<=T[i]*V[i]);check(G[i]**2n<=T[i]*U[i]);}
   check(C*A>=B*B);check(S(G)**2n<=A*B);
   // Unnormalized original signed cofactor observation. Exact field-law
   // change is centered; variance source bound is checked in integer form.
   const J=[-h-1n,u,-v],x=S(J.map((j,i)=>j*T[i])),y=S(J.map((j,i)=>j*U[i]));
   const z=S(J.map((j,i)=>j*j*T[i]));
   check((A*y-B*x)**2n <= (z*A-x*x)*(C*A-B*B));
   // Actual two-observable triangle for signed and absolute marks.
   const J2=[-h,u+1n,v];const L=S(J.map((j,i)=>abs(A*U[i]*J2[i]-B*T[i]*j)));
   const LA=S(J.map((j,i)=>abs(A*U[i]*abs(J2[i])-B*T[i]*abs(j))));
   const split=S(J.map((j,i)=>A*U[i]*abs(J2[i]-j)+abs(j)*abs(A*U[i]-B*T[i])));
   check(LA<=L);check(L<=split);
 }
}
console.log(count+" exact Cayley, mass-polynomial and moving-mark fixtures");
