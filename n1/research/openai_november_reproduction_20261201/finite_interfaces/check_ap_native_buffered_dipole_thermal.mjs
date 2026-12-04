
import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a), q=(a,b=1n)=>{const g=gcd(a,b);return [a/g,b/g]}, 
mul=([a,b],[c,d])=>q(a*c,b*d),add=([a,b],[c,d])=>q(a*d+b*c,b*d),inv=([a,b])=>q(b,a),
sub=([a,b],[c,d])=>q(a*d-b*c,b*d),
pow=([a,b],n)=>q(a**BigInt(n),b**BigInt(n)), lt=([a,b],[c,d])=>a*d<c*b, one=q(1n);
let count=0;
for(let a=1n;a<=7n;a++)for(let b=1n;b<=7n;b++) for(let N=4;N<=17;N++)for(let l=1;l<N;l++){
 const s=q(a,b), K=(s,l)=>mul(pow(inv(s),l),inv(add(one,pow(inv(s),N))));
 assert.deepEqual(K(s,l),K(inv(s),N-l));count++;
 const sm=lt(s,one)?s:inv(s);
 assert(lt(K(s,l),pow(sm,Math.min(l,N-l))));count++;
}
for(let i=1n;i<=20n;i++)for(let j=0n;j<=20n;j++){
 const a=q(i,20n), b=q(j,20n);assert(!lt(mul(q(16n),add(pow(a,5),pow(b,2))),pow(add(a,b),5)));count++;
}
for(let i=1n;i<=20n;i++){
 const rate=q(i,i+2n);const mass=[q(2n,11n),q(3n,11n),q(1n,11n),q(5n,11n)];
 let direct=q(0n), nested=q(0n), accum=q(0n);
 for(let k=0;k<mass.length;k++){
  const w=pow(rate,k);direct=add(direct,mul(mass[k],w));accum=add(accum,mass[k]);
  nested=add(nested,mul(accum,k+1===mass.length?w:sub(w,pow(rate,k+1))));
 }
 assert.deepEqual(direct,nested);count++;
}
for(let i=1n;i<=7n;i++)for(let j=1n;j<=7n;j++){
 const a=q(i,9n),b=q(j,9n),c=q(1n,3n),d=q(1n,7n);
 const lhs=pow(add(mul(a,b),mul(c,d)),2),rhs=mul(add(pow(a,2),pow(c,2)),add(pow(b,2),pow(d,2)));
 assert(!lt(rhs,lhs));count++;
}
console.log(count+" exact AP reciprocal, tail, patch, and mixed checks");
