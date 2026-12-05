const A=require('node:assert/strict');
let chord=0,ward=0,mom=0;
for(let x=0n;x<=8n;x++)for(let y=0n;y<=8n;y++)for(let n=1n;n<=15n;n++){
 let d=0n;for(let j=0n;j<n;j++)d+=x**j*y**(n-1n-j);
 A((x-y)*d===x**n-y**n);chord++;
}
for(let i=0;i<500;i++){
 let a=Array.from({length:6},(_,j)=>BigInt((i*(j+11)+j*j)%97-48));
 let d=Array.from({length:6},(_,j)=>BigInt((i*(j+5)-3*j*j)%91-45));
 let x=a[1]*d[2]+a[2]*d[1]-a[0]*d[3]-a[3]*d[0];
 let y=a[1]*(d[2]+d[0])-a[0]*(d[3]+d[1])+(a[2]+a[0])*d[1]-(a[3]+a[1])*d[0];
 A(x===y);ward++;
}
A((16n-8n)*16n===8n*16n);mom++; // 1/8−1/16=1/16 via common denominator 128
console.log({chord,ward,mom});