import assert from "node:assert/strict";
const g=(a,b)=>b?g(b,a%b):a<0n?-a:a;
const q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);const c=g(a,b);return [a/c,b/c];};
const S=([a,b],[c,d])=>q(a*d-b*c,b*d), M=([a,b],[c,d])=>q(a*c,b*d), D=([a,b],[c,d])=>q(a*d,b*c);
const P=([a,b],r)=>r<0?q(b**BigInt(-r),a**BigInt(-r)):q(a**BigInt(r),b**BigInt(r));
const le=([a,b],[c,d])=>a*d<=b*c;
let count=0;const ok=x=>{assert(x);count++;}, eq=(x,y)=>{assert.deepStrictEqual(x,y);count++;};
for(let b=2;b<=30;b++)for(let j=1;j<b;j++){
 const x=q(j,b), y=S(q(1),x),a=q(1,b);
 for(let k=0;k<=14;k++){
  const amp=D(P(y,2),M(P(a,2),x));
  eq(M(M(M(a,P(a,k)),amp),x),M(P(y,2),P(a,k-1)));
 }
 if (2*j>=b){
  let n=0;for(let r=1;r<=2*b/(b-j);r++)if(r*(b-j)>=b){n++;ok(le(q(1,64),P(x,r)));}
  ok(n*(b-j)*2>=b);
 }
}
for(let N=36;N<=600;N++){
 let n=0;for(let j=0;j<N;j++)if(4*j<N||4*j>3*N)n++;
 ok(36*n<=19*N);
 ok(2n*(BigInt(N)**3n-BigInt(n)**3n)**3n>BigInt(N)**9n);
}
for(let R=1;R<=256;R++){
 let r=BigInt(R);const count=(4n*r-1n)**9n-(2n*r-1n)**9n;
 ok(count>=r**9n);ok(count<=(4n*r)**9n);
}
console.log(count+" exact free AP collision checks");
