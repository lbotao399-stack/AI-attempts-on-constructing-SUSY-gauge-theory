// Exact 2-by-4 periodic strip; same GF(2) identities for full 4D torus.
const X=2,T=4,V=X*T,M=2*V,F=(1<<M)-1;
const id=(x,t,mu)=>2*((t%T)*X+x%X)+mu;
const pla=[];let cuts=0;
for(let t=0;t<T;t++)for(let x=0;x<X;x++){
 const p=(1<<id(x,t,0))^(1<<id(x+1,t,1))^(1<<id(x,t+1,0))^(1<<id(x,t,1));
 pla.push(p); if(t%2===1) cuts|=(1<<id(x,t,1));
}
const pr=new Int8Array(1<<M);pr[0]=1;for(let i=1;i<=F;i++)pr[i]=-(pr[i>>>1])*(i&1?1:-1);
const prod=a=>a.reduce((u,v)=>u*v,1n);
function surf(ch,a,b){
 let sum=0n; for(let s=0;s<(1<<V);s++){let bd=0,z=1n;for(let p=0;p<V;p++){const on=(s>>p)&1; if(on)bd^=pla[p];z*=on?b[p]:a[p];}if(bd===ch)sum+=z;}return sum;
}
function raw(a,b,ch,g){
 let z=BigInt(pr[ch&g]);for(let p=0;p<V;p++)z*=a[p]+b[p]*BigInt(pr[g&pla[p]]);return z;
}
function filter(mask,fn){let z=0n;for(let b=mask;;b=(b-1)&mask){z+=fn(b);if(!b)return z;}}
const chars=[0,pla[0],pla[1]^pla[6],(1<<id(0,0,0))^(1<<id(1,0,0)),(1<<id(0,0,0))^(1<<id(1,0,0))^(1<<id(0,2,0))^(1<<id(1,2,0))];
let n=0;
for(let seed=0;seed<8;seed++){
 const a=pla.map((_,i)=>BigInt(4+(i+seed)%4)),b=pla.map((_,i)=>(i+seed)%3===0? a[i]*BigInt(seed%2?1:-1) : BigInt(((i+2)*3+seed*7)%7-3));
 const lift=0x5577^(157*seed), b2=b.map((q,i)=>q*BigInt(pr[lift&pla[i]]));
 for(const ch of chars){const brute=filter(F,g=>raw(a,b,ch,g));
 if(brute!==BigInt(1<<M)*surf(ch,a,b))throw Error('surface');
 if(surf(ch,a,b2)!==BigInt(pr[lift&ch])*surf(ch,a,b))throw Error('lift');n+=2;}
 for(let z=0;z<16;z++){
  const cage=(0xaaaa ^ (seed*44+z*419))&(F^cuts), mask0=(1<<id(0,1,1))^(1<<id(1,1,1)), mask1=cuts^mask0;
  const brute=filter(cuts,g=>raw(a,b,0,cage^g));
  let base=1n;for(let p=0;p<V;p++)if(!(pla[p]&cuts))base*=a[p]+b[p]*BigInt(pr[cage&pla[p]]);
  const layer=mask=>filter(mask,g=>{let v=1n;for(let p=0;p<V;p++)if(pla[p]&mask)v*=a[p]+b[p]*BigInt(pr[(cage^g)&pla[p]]);return v;});
  if(brute!==base*layer(mask0)*layer(mask1))throw Error('cut factor');n++;
 }
}
console.log(n);