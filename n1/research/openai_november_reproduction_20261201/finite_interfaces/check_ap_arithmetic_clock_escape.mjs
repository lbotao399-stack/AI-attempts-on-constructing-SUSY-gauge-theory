const pow=(z,k)=>z**BigInt(k);
const bc=(n,k)=>{let a=1n;for(let j=1;j<=k;j++)a=a*BigInt(n+1-j)/BigInt(j);return a};
const vadd=(a,b)=>a.map((x,i)=>x+b[i]), vscale=(a,b)=>a.map(x=>x*b);
const psd=([a,b,c])=>a>=0n&&c>=0n&&a*c>=b*b;
const eq=(a,b)=>a.every((x,i)=>x===b[i]);
let checks=0;
for(let f=1;f<=256;f++){
  const rows=Array.from({length:9},(_,i)=>{const u=BigInt((f*3+i*13)%17-8),v=BigInt((f*7+i*19)%13-6);return {g:(f*5+i*7)%11-5,m:[u*u,u*v,v*v]}});
  for(const k of [2,4,6,8]) {
    let fromClock=[0n,0n,0n],direct=[0n,0n,0n];
    for(let j=0;j<=k;j++){
      let clock=[0n,0n,0n];
      for(const {g,m} of rows)clock=vadd(clock,vscale(m,pow(2n,5*k-j*g)));
      fromClock=vadd(fromClock,vscale(clock,bc(k,j)*(j%2?-1n:1n)));
    }
    for(const {g,m} of rows)direct=vadd(direct,vscale(m,pow(32n-pow(2n,5-g),k)));
    if(!eq(fromClock,direct)||!psd(direct)) throw Error("even binomial Gram");
    checks+=2;
    for(let L=1;L<=5;L++){
      let tail=[0n,0n,0n];
      for(const {g,m} of rows)if(g>=L)tail=vadd(tail,m);
      if(!psd(vadd(direct,vscale(tail,-pow(32n-pow(2n,5-L),k)))))throw Error("positive gap tail");
      checks++;
    }
  }
}
console.log(checks+" exact native binomial and matrix tail fixtures passed");
