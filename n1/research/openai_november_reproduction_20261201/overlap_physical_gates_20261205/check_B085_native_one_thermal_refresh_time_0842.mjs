// Exact finite checks for native low/high band comparison and central product moments.
let count=0;const ck=b=>{if(!b)throw Error("band or quaternion check");count++;};
for(let B=1;B<=4096;B++){
 const h=Math.ceil(Math.sqrt(B)),L=h;
 // j<=h has bounded representation count, and (j+1)^2 j^-4 <=4/j² afterwards.
 let low=0n;for(let j=1;j<=L;j++)low+=BigInt((j+1)**2);
 ck(low<=4n*BigInt(h)**3n);
 // For tail j>L, j^-2 <= 1/[j(j-1)] exactly; latter telescopes.
 for(let j=L+1;j<=L+8;j++)ck(BigInt(j)*(BigInt(j)-1n)<=BigInt(j)**2n);
 // Every high envelope with (lambda,j+1) is dominated by the claimed inverse-square one.
 for(let j=L+1;j<=L+8;j++){const d=BigInt(j+1),l=BigInt(j*(j+2));ck(d*d*BigInt(j*j)<=4n*l*l);}
}
for(let L=1;L<=64;L++)for(let k=0;k<=9;k++){
 const lo=L*(2**k),hi=2*lo;
 let a=0n;for(let j=lo;j<hi;j++)a+=BigInt(j*j);
 ck(a<=4n*BigInt(lo)**3n);
 // The exponential dyadic costs after the transition are summable since 4^k >= 4k for k>=1.
 if(k)ck(4n**BigInt(k)>=4n*BigInt(k));
}
// Quaternions with integer numerators and common denominator 5.
// Two conjugate-pairs yield a scalar mean 3/5; insertion of a traceless deterministic factor
// leaves the scalar mean zero for every placement, exactly at all tested lengths.
function mul(a,b){
 const [t,x,y,z]=a,[u,v,w,s]=b;
 return [t*u-x*v-y*w-z*s,t*v+x*u+y*s-z*w,t*w-x*s+y*u+z*v,t*s+x*w-y*v+z*u];
}
const Q=[[3n,4n,0n,0n],[3n,-4n,0n,0n],[3n,0n,4n,0n],[3n,0n,-4n,0n]];
for(let K=0;K<=5;K++)for(let j=0;j<=K;j++){
 let own=[0n,0n,0n,0n],out=[0n,0n,0n,0n];
 const step=(k,a,b)=>{
 if(k===j)b=mul(b,[0n,0n,0n,1n]);
 if(k===K){for(let u=0;u<4;u++){own[u]+=a[u];out[u]+=b[u];}return;}
 for(const x of Q)step(k+1,mul(a,x),mul(b,x));
 };
 step(0,[1n,0n,0n,0n],[1n,0n,0n,0n]);
 const w=12n**BigInt(K);
 ck(own[0]===w&&own.slice(1).every(x=>x===0n));ck(out[3]===w&&out.slice(0,3).every(x=>x===0n));
}
console.log(`${count} exact band and ordered quaternion checks passed.`);
