import assert from 'node:assert/strict';
let checks=0;
const ck=x=>{assert.ok(x);checks++};
const eq=(a,b)=>{assert.equal(a,b);checks++};
const sq=x=>x*x, sum=v=>v.reduce((a,b)=>a+b,0n);
const tuple=(n,base)=>Array.from({length:base**n},(_,j)=>Array.from({length:n},(_,i)=>Math.floor(j/base**i)%base));
for(const n of [3,6,9])for(let t=1n;t<=12n;t++){
 // Rational unit normal from the exact stereographic chart on S^(n−1).
 const u=Array.from({length:n-1},(_,i)=>(t*BigInt(i+2)+7n)%11n-5n);
 const B=13n,S=sum(u.map(sq)),d=B*B+S,w=[B*B-S,...u.map(a=>2n*B*a)];
 eq(sum(w.map(sq)),d*d);
 for(const corner of tuple(n,2)){
  const z=w.map((a,i)=>8n*a+(corner[i]?d:-d)), den=16n*d;
  ck(sum(z.map(sq))<den*den);       // cube lies in normalized unit ball
  ck(sum(z.map((a,i)=>a*w[i]))>0n); // cube lies in retained gradient half-space
 }
}
const bin=(a,b)=>{let x=1n;for(let k=1;k<=b;k++)x=x*BigInt(a+1-k)/BigInt(k);return x};
const shift=(c,a)=>c.map((_,j)=>sum(c.slice(j).map((x,k)=>x*bin(j+k,j)*a**BigInt(k))));
const norm=c=>sum(c.map(x=>x<0n?-x:x));
for(let d=1;d<=12;d++)for(let t=1;t<=20;t++){
 const c=Array.from({length:d+1},(_,i)=>BigInt((t*(13*i+5)+17)%31-15));
 const a=BigInt(t%9-4),p=shift(c,a),q=shift(p,-a);
 for(let j=0;j<=d;j++)eq(q[j],c[j]);
 ck(norm(c)<=norm(p)*(1n+(a<0n?-a:a))**BigInt(d));
 const a0=BigInt(t+2), scaled=c.map((x,j)=>x*a0**BigInt(d-j));
 ck(norm(scaled)>=norm(c));
}
for(let L=2;L<=13;L++)for(let m=0;m<L;m++){
 // Exact Haar/Fubini counting on a nonuniform target against a moving cyclic cap.
 const weights=Array.from({length:L},(_,x)=>BigInt((x+3)*(x+7)));
 const vals=Array.from({length:L},(_,x)=>BigInt((x%2?1:-1)*(x+11)));
 const W=weights.map((x,i)=>x*(vals[i]<0n?-vals[i]:vals[i]));
 const shifts=Array.from({length:m+1},(_,i)=>i);
 const sums=weights.map((_,x)=>sum(shifts.map(s=>W[(x+s)%L])));
 eq(sum(sums),BigInt(m+1)*sum(W));
}
for(let n=2;n<=8;n++)for(let t=1;t<=16;t++){
 // Conditional variance numerator for finite absolute Gibbs measures, including zeros.
 const A=Array.from({length:n},(_,i)=>BigInt((t*(i+7)+i*i)%19));
 const f=Array.from({length:n},(_,i)=>BigInt(i*i-2*i-t));
 const W=sum(A), q=sum(A.map((p,i)=>p*f[i])), q2=sum(A.map((p,i)=>p*f[i]**2n));
 const varNum=W*q2-q*q;
 const sqNum=sum(A.flatMap((a,i)=>A.map((b,j)=>a*b*(f[i]-f[j])**2n)));
 eq(sqNum,2n*varNum);
 const base=BigInt(2*t+1), le=BigInt(t%13+1), re=le+BigInt(t%5);
 ck(base*re*sqNum>=base*le*sqNum);
}
console.log({checks});
