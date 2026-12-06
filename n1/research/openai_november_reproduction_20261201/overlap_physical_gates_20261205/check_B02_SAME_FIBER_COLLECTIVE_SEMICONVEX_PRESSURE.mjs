// Integer-rational replay for the 4D radial comparison.
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const F=(a,b=1n)=>{const d=gcd(a,b);return[a/d,b/d]};
const add=([a,b],[c,d])=>F(a*d+b*c,b*d),mul=([a,b],[c,d])=>F(a*c,b*d);
const le=([a,b],[c,d])=>a*d<=c*b;
const pw=([a,b],j)=>F(a**BigInt(j),b**BigInt(j));
const fact=j=>{let n=1n;for(let k=2;k<=j;k++)n*=BigInt(k);return n};
const bin=(m,i)=>fact(m)/(fact(i)*fact(m-i));
let n=0;const ck=x=>{if(!x)throw Error("check "+n);n++};
// Angular series for exp(L h_1) in d=4: even radial coefficients only.
// Multiply by (1-r^2)^m as a collective Gaussian analogue, with uniform factor 2
// on R^2<=1/(2m); exact integration of each monomial tests both raw powers.
for(let m=1;m<=12;m++)for(let l=0;l<=8;l++)for(let rr=1;rr<=5;rr++){
 const R=F(1n,BigInt(rr*(m+1)));
 const A=Array.from({length:7},(_,j)=>F(BigInt(l)**BigInt(2*j),4n**BigInt(j)*fact(j)*fact(j+1)));
 function integ(s,t,penalty){
  let y=F(0n);
  for(let j=0;j<A.length;j++)for(let i=0;i<=(penalty?m:0);i++){
    const d=4+t+2*j+2*i;
    y=add(y,mul(A[j],mul(F((i%2?-1n:1n)*bin(m,i),BigInt(d)),pw(s,d))));
  }
  return y;
 }
 for(let a=2;a<=7;a++){
   const s=mul(R,F(1n,BigInt(a))),r=F(1n,BigInt(a));
   for(const t of [0,2]){
      const bare=integ(s,t,false),full=integ(R,t,false),pen=integ(s,t,true),outer=integ(R,t,true);
      ck(le(bare,mul(pw(r,4+t),full)));ck(le(pen,bare));ck(le(full,mul(F(2n),outer)));
      ck(le(pen,mul(F(2n),mul(pw(r,4+t),outer))));
   }
   ck(le(mul(mul(F(2n,3n),pw(R,2)),integ(R,0,false)),integ(R,2,false)));
   ck(le(integ(s,0,true),mul(mul(F(3n),pw(F(R[1],R[0]),2)),mul(pw(r,4),integ(R,2,true)))));
 }
}
console.log(n+" exact rational comparisons");
