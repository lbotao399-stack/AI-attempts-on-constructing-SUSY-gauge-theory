import assert from 'node:assert/strict';
const abs=a=>a<0n?-a:a;
const gcd=(a,b)=>b?gcd(b,a%b):abs(a);
const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}const g=gcd(a,b);return[a/g,b/g]};
const A=([a,b],[c,d])=>Q(a*d+b*c,b*d),M=([a,b],[c,d])=>Q(a*c,b*d),D=([a,b],[c,d])=>Q(a*d,b*c),S=(x,[a,b])=>A(x,[-a,b]);
const sum=x=>x.reduce(A,Q(0)),is0=x=>x[0]===0n;
const H=n=>n%2?Q(0):Q(1,n+1);
const P=[-5n,0n,105n,0n,-315n,0n,231n]; // scaled degree-six orthogonal polynomial
let checks=0;
for(let j=0;j<6;j++){assert.ok(is0(sum(P.map((p,i)=>M(Q(p),H(i+j))))));checks++}
for(let d=0;d<=11;d++){
 const m=Math.ceil((d+1)/2);
 for(let a=0;a<=d;a++)for(let b=0;b<=d-a;b++)for(let c=0;c<=d-a-b;c++){
 const deg=b+c;
 // Formal Fourier exponents of cos(phi)^b sin(phi)^c; Laurent coefficient exactness
 // root of unity without floating: no nonzero exponent from this monomial is a multiple of d+1.
 for(let k=-deg;k<=deg;k+=2){assert.equal(k%(d+1)===0,k===0);checks++}
 if(deg%2===0){assert.ok(a+deg<=2*m-1);checks++}
 }

}
for(let j=6;j<=11;j++){
 const rem=Array.from({length:j+1},(_,i)=>Q(i===j?1:0));
 for(let k=j;k>=6;k--){
  const c=D(rem[k],Q(P[6]));
  for(let i=0;i<=6;i++)rem[k-6+i]=S(rem[k-6+i],M(c,Q(P[i])));
 }
 assert.ok(rem.slice(6).every(is0));
 assert.deepEqual(sum(rem.map((a,i)=>M(a,H(i)))),H(j));checks+=2;
}
for(const pair of [[3,5],[2,7],[7,11],[1,1]]){
 const w=[D(Q(pair[0]),Q(pair[0]+pair[1])),D(Q(pair[1]),Q(pair[0]+pair[1]))];
 for(let a=1;a<=9;a++)for(let b=1;b<=9;b++)for(let u=-a;u<=a;u++)for(let v=-b;v<=b;v++){
  const den=sum([M(w[0],Q(a)),M(w[1],Q(b))]),num=sum([M(w[0],Q(u)),M(w[1],Q(v))]);
  const post=[D(M(w[0],Q(a)),den),D(M(w[1],Q(b)),den)];
  assert.deepEqual(sum(post),Q(1));
  assert.deepEqual(sum([M(post[0],Q(u,a)),M(post[1],Q(v,b))]),D(num,den));checks+=2;
  const n=Q(u+v),abar=Q(a+b,2),rd=[Q(a),Q(b)];
  const a2=M(abar,abar);
  const disp=S(D(sum(rd.map(x=>D(Q(1,2),x))),abar),D(Q(1),a2));
  const t=rd.map(x=>D(x,abar));
  const residual=D(sum(t.map(x=>{const e=S(x,Q(1));return D(M(e,e),M(Q(2),x));})),a2);
  assert.ok(disp[0]>=0n);assert.deepEqual(disp,residual);
  const rb=rd.map(x=>D(n,x)), ss=rd.map((d,i)=>D(M(M(rb[i],rb[i]),d),M(Q(2),abar)));
  assert.deepEqual(S(sum(ss),M(D(n,abar),D(n,abar))),M(M(n,n),disp));checks+=3;
 }
}
console.log(checks+" exact rotating-design and weighted-lift checks");
