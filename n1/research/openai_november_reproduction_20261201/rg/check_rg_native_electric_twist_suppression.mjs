import assert from 'node:assert/strict';
let n=0;const eq=(a,b)=>{assert.strictEqual(a,b);n++;},ok=x=>{assert(x);n++;};
const rng=n=>Array.from({length:n},(_,i)=>i),pop=x=>x?1+pop(x&(x-1)):0;
for(let m=2;m<=7;m++){const s=rng(1<<m),even=s.filter(x=>!(pop(x)%2)),odd=s.filter(x=>pop(x)%2);
 for(let seed=1;seed<=3;seed++){
 const ws=s.map(x=>rng(m).reduce((v,i)=>v*BigInt(i+seed+(((x>>i)&1)?0:5)),1n));
 const a=even.reduce((v,x)=>v+ws[x],0n),b=odd.reduce((v,x)=>v+ws[x],0n);
 for(const eta of odd)for(const z of odd){
   eq(even.reduce((v,x)=>v+ws[x^z],0n),b);
   const tw=even.reduce((v,x)=>v+ws[x^z^eta],0n);eq(tw,a);ok(tw>=ws[0]);
 }
 }}
const abs=x=>x<0n?-x:x;
for(let a=1n;a<=7n;a++)for(let b=0n;b<=a;b++)for(let N=2;N<=8;N++){
 const z=[0,1].map(t=>rng(1<<N).reduce((v,bits)=>{
 let w=1n;for(let i=0;i<N;i++){const x=(bits>>i)&1,y=i+1===N?(bits&1)^t:(bits>>(i+1))&1;w*=x===y?a:b;}return v+w;},0n));
 eq(z[0],(a+b)**BigInt(N)+(a-b)**BigInt(N));eq(z[1],(a+b)**BigInt(N)-(a-b)**BigInt(N));ok(abs(z[1])<=z[0]);
}
for(let i=-6n;i<=6n;i++)for(let j=-6n;j<=6n;j++)for(let k=-3n;k<=3n;k++)ok(abs(2n*(i*j+j*k))<=i*i+2n*j*j+k*k);
console.log(n+' exact electric-twist fiber and thermal trace checks');
