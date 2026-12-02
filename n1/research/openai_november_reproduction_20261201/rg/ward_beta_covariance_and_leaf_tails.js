"use strict";
const ok=require("node:assert/strict");
const det=A=>A[0]*A[3]-A[1]*A[2], add=(A,B)=>A.map((x,i)=>x+B[i]), times=(A,c)=>A.map(x=>x*c);
const twiceD=(A,B)=>det(add(A,B))-det(A)-det(B);
let n=0;
for(let j=0;j<120;j++){
 const C=[1,2,3].map((k)=>[0,1,2,3].map(i=>BigInt(((17*j+11*i+9*k+3*j*i*k)%41)-20)));
 const S=[3n,7n,11n], w=[2n,3n,5n], z=10n;
 const M=C.reduce((a,A,i)=>add(a,times(A,w[i])),[0n,0n,0n,0n]);
 const Q=C.reduce((a,A,i)=>add(a,times(A,w[i]*S[i])),[0n,0n,0n,0n]);
 let ds=0n,d=0n,act=0n;
 for(let i=0;i<3;i++){act+=w[i]*S[i];for(let k=0;k<3;k++){
  const v=twiceD(C[i],C[k])*w[i]*w[k];d+=v;ds+=v*(S[i]+S[k]);}}
 ok(d===2n*det(M));ok(ds===2n*twiceD(M,Q));
 ok(ds*z-2n*act*d===2n*(z*twiceD(M,Q)-2n*act*det(M)));n+=3;
}
const fact=n=>{let r=1n;for(let j=2n;j<=n;j++)r*=j;return r;};
const d=4000000n,x=8601n**2n,j=151n;
const qn=x**j,qd=d**j*fact(j)*fact(j+1n);
const y=152n*153n*d;
const bn=qn*(30300n+8601n)*y, bd=qd*30300n*(y-x);
ok(bn*10n**40n<26n*bd);n++;
const ex=2867n,ed=800n,K=25n, base=ed**K*fact(K);
let expLower=0n;for(let l=0n;l<=K;l++)expLower+=ex**l*ed**(K-l)*(fact(K)/fact(l));
ok(expLower>36n*base);n++;
console.log(n+" exact checks");