import assert from 'node:assert/strict';
const gcd=(x,y)=>y?gcd(y,x%y):(x<0n?-x:x);
const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}const g=gcd(a,b);return[a/g,b/g]};
const add=([a,b],[c,d])=>Q(a*d+b*c,b*d),mul=([a,b],[c,d])=>Q(a*c,b*d),neg=([a,b])=>[-a,b],sub=(a,b)=>add(a,neg(b)),div=([a,b],[c,d])=>Q(a*d,b*c),sq=x=>mul(x,x);
const cmp=([a,b],[c,d])=>a*d-b*c;
const nodes=[];
const w0=Q(4,315),w1=Q(64,2835),w2=Q(27,1280);
const w3=div(sub(Q(1),add(add(mul(Q(6),w0),mul(Q(12),w1)),mul(Q(8),w2))),Q(24));
const signs=[-1,1];
for(let ax=0;ax<3;ax++)for(const x of signs)nodes.push([[0,1,2].map(i=>i===ax?x:0),1,w0]);
for(let ax=0;ax<3;ax++)for(const x of signs)for(const y of signs){let j=0;nodes.push([[0,1,2].map(i=>i===ax?0:[x,y][j++]),2,w1]);}
for(const x of signs)for(const y of signs)for(const z of signs)nodes.push([[x,y,z],3,w2]);
for(let ax=0;ax<3;ax++)for(const x of signs)for(const y of signs)for(const z of signs)nodes.push([[x,y,z].map((t,j)=>j===ax?3*t:t),11,w3]);
assert.equal(nodes.length,50);
const counts=new Map();
for(const [u,d,w] of nodes)for(const [v,e,z] of nodes){let s=u.reduce((a,b,j)=>a+b*v[j],0);let q=Q(s*s,d*e), k=q.join('/');
 counts.set(k,add(counts.get(k)??Q(0),mul(w,z)));}
const omega=Array.from({length:17},()=>Q(0));
for(const [k,w] of counts){
 const x2=Q(...k.split('/'));let a=Q(1),b=Q(1);
 // P_n(x) = (x if n odd, else 1) times a rational polynomial in x^2.
 for(let n=0;n<=32;n++){
  if(n%2===0)omega[n/2]=add(omega[n/2],mul(w,a));
  const f=n%2===0?Q(1):x2,c=div(sub(mul(Q(2*n+1),mul(f,a)),mul(Q(n),b)),Q(n+1));
  b=a;a=c;
 }
}
assert.deepEqual(omega[0],Q(1));for(let l=1;l<=5;l++) assert.deepEqual(omega[l],Q(0));
for(const x of omega)assert.ok(cmp(x,Q(0))>=0n&&cmp(x,Q(1))<=0n);
assert.deepEqual(omega[6],Q(8238761,51749280));
let checks=25;
const plus=a=>a.reduce(add,Q(0));
for(let a=1;a<=9;a++)for(let b=a+1;b<=14;b++)for(let M=1;M<=8;M++){
 const d0=Q(a),d1=Q(b),mean=div(add(d0,d1),Q(2));let total=Q(0),variance=Q(0),recovered=Q(0),sqread=Q(0);
 for(let k=0;k<=M;k++){
  const c=(n,k)=>k===0?1n:BigInt(n)*c(n-1,k-1)/BigInt(k);
  const D=div(add(mul(Q(k),d0),mul(Q(M-k),d1)),Q(M)),mass=Q(c(M,k),1n<<BigInt(M)),biased=mul(mass,div(D,mean));
  const g=div(Q(1),D);
  recovered=add(recovered,mul(biased,g));sqread=add(sqread,mul(biased,sq(g)));
  const x=sub(D,mean); variance=add(variance,mul(mass,sq(x)));
  total=add(total,mul(mass,div(sq(x),mul(mean,D))));
 }
 assert.deepEqual(variance,div(sq(sub(d1,d0)),Q(4*M)));
 assert.deepEqual(recovered,div(Q(1),mean));
 assert.deepEqual(sub(sqread,sq(recovered)),mul(sq(recovered),total));
 assert.ok(cmp(total,div(variance,mul(mean,d0)))<=0n);checks+=4;
}
console.log({checks,dotSquares:counts.size,omega:omega.map(x=>x.map(String))});
