// Deterministic exact fixtures; the continuous Haar and Pf likelihood bounds are analytic.
import assert from 'node:assert/strict';
let checks=0;
const ck=x=>{assert(x);checks++};
const choose=(n,k)=>{let x=1n;for(let i=1;i<=k;i++)x=x*BigInt(n+1-i)/BigInt(i);return x;};
for(let l=4;l<=12;l++) {
 const sites=[];
 for(let x=1;x<l-1;x++) for(let y=1;y<l-1;y+=2)
  for(let z=1;z<l-1;z+=2) for(let t=1;t<l-1;t+=2)sites.push([x,y,z,t]);
 const selected=new Set(sites.map(v=>v.join()));
 for(const a of sites) {
   for(let d=1;d<4;d++)for(const s of [-1,1]){
    const b=a.slice();b[d]+=s;ck(!selected.has(b.join()));
   }
   const y=a.slice();y[1]++;ck(y[1]<l);
 }
}
for(let n=1;n<=100;n++)for(let p=2;p<=12;p++){
 const k0=Math.ceil(n/2);
 let numerator=0n;for(let k=k0;k<=n;k++)
   numerator+=choose(n,k)*BigInt(p-1)**BigInt(n-k);
 ck(numerator<=2n**BigInt(n)*BigInt(p)**BigInt(n-k0));
}
for(let n=3;n<=25;n++) {
 // Periodic resolvent (h + W)u=V with h=1, W nearest-neighbor half-Laplacian.
 // Choose a nonnegative rational 'u' with bounded oscillation; force zeros of V in extra geometric fixtures.
 for(let o=1;o<=4;o++) {
  const u=Array.from({length:n},(_,i)=>BigInt(5+(i*7+o*i*i)%4));
  const V=u.map((v,i)=>4n*v-u[(i+n-1)%n]-u[(i+1)%n]); // V scaled by two.
  ck(V.every(x=>x>=0n));
  const umax=u.reduce((a,b)=>a>b?a:b);
  ck(V.some((v,i)=>v>0n&&u[i]===umax));
  ck(V.reduce((a,b)=>a+b,0n)===2n*u.reduce((a,b)=>a+b,0n));
  ck(2n*BigInt(n)*umax>=V.reduce((a,b)=>a+b,0n));
 }
}
for(let n=3;n<=75;n++){
 const u=Array.from({length:n},(_,i)=>2n**BigInt(i)+2n**BigInt(n-i));
 const V=u.map((v,i)=>5n*v-2n*(u[(i+n-1)%n]+u[(i+1)%n])); // four times source at h=1/4
 ck(V[0]>0n&&V.slice(1).every(x=>x===0n));ck(u.every(x=>x<=u[0]));
 ck(V[0]===u.reduce((a,b)=>a+b,0n));ck(BigInt(n)*u[0]>=V[0]);
}
console.log(checks+' exact geometric, subset-count and periodic Green checks');
