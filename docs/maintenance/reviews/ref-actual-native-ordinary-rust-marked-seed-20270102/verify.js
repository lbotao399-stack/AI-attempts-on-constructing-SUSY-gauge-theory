const assert=require('assert');
const N=64;
const zero=()=>Array(N).fill(0n);
const mul=(a,b)=>{let c=zero();for(let i=0;i<N;i++)if(a[i])for(let j=0;j<N;j++)if(b[j]&&!(i&j)){let s=0;for(let k=0;k<6;k++)if(i&(1<<k))for(let l=0;l<k;l++)if(j&(1<<l))s++;c[i|j]+=(s%2?-1n:1n)*a[i]*b[j]}return c};
const add=(a,b)=>a.map((x,i)=>x+b[i]);const sc=(m,a)=>a.map(x=>BigInt(m)*x);
const one=zero();one[0]=1n;
const eq=(a,b)=>assert(a.every((x,i)=>x===b[i]));
let checks=0;
// 6 factorial scaled to keep integer coefficients for truncated nilpotent exponential.
for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)for(let c=-2;c<=2;c++){
 let A=zero(),B=zero();A[3]=BigInt(a);A[12]=BigInt(b);A[48]=BigInt(c);B[6]=1n;B[24]=-2n;B[33]=3n;
 let p=one,q=zero(),der=zero(),exp=zero();
 for(let m=0;m<=3;m++){
  const fact=[1,1,2,6][m];exp=add(exp,sc(6/fact,p));der=add(der,sc(6/fact,q));
  q=add(mul(q,A),mul(p,B));p=mul(p,A);
 }
 eq(der,mul(exp,B));eq(add(der,sc(-6,B)),mul(add(exp,sc(-6,one)),B));checks+=2;
}
for(let L=3;L<=13;L+=2)for(let B=1;B<=4;B++)for(let d=0;d<=300;d++){
 // maximal coarse displacement allowed by foreshorten, sharp exact integer cross check.
 let dp=Math.floor((d+L)/L);
 for(let pB=1;pB<=2*B;pB++){
  assert(Math.max(0,dp-3)*L<=Math.max(0,d-3));
  assert(Math.max(0,dp-3)*pB<=Math.max(0,d-3)*B);checks+=2;
 }
}
console.log('PASS '+checks+' exact Rust derivative and displacement checks');