const assert=require('assert');let c=0;
// Exact polynomial Jensen checks for positive truncations of exp(t^2).
// Rational row weights a/4, b/4; the remaining weight at zero.
for(let a=0;a<=4;a++)for(let b=0;b<=4-a;b++)for(let x=-6;x<=6;x++)for(let y=-6;y<=6;y++)for(let s of [-1,1])for(let k=1;k<=4;k++){
 const z=BigInt(a*x+s*b*y),p=2n*BigInt(k),d=4n**(p-1n);
 assert(z**p<=d*(BigInt(a)*BigInt(x)**p+BigInt(b)*BigInt(y)**p));c++;
}
// Deterministic union-max threshold checks with fully correlated rows.
for(let n=1;n<=8;n++)for(let m=0;m<256;m++)for(let t=0;t<8;t++){
 const xs=Array.from({length:n},(_,i)=>((m>>i)&1)*(i+1));
 assert(Number(Math.max(...xs)>t)<=xs.filter(x=>x>t).length);c++;
}
console.log('PASS '+c+' exact Jensen and correlated union checks');