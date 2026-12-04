import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}const d=gcd(a,b);return[a/d,b/d];};
const add=([a,b],[c,d])=>q(a*d+b*c,b*d),neg=([a,b])=>[-a,b],sub=(v,w)=>add(v,neg(w));
const mul=([a,b],[c,d])=>q(a*c,b*d),div=([a,b],[c,d])=>q(a*d,b*c),sq=x=>mul(x,x);
const cmp=([a,b],[c,d])=>a*d-b*c,plus=a=>a.reduce(add,q(0));
const C=(n,j)=>j===0?1n:BigInt(n)*C(n-1,j-1)/BigInt(j);
let count=0;
for(let u=1;u<8;u++)for(let w=u+1;w<10;w++)for(let v=1;v<=u;v++)for(let M=1;M<=6;M++){
 const a=q(u+w,2),N=q(v),r=div(N,a);
 let E=q(0),E2=q(0),raw=q(0),tail=q(0),two=q(0);
 for(let j=0;j<=M;j++){
  const D=q(j*u+(M-j)*w,M),p=q(C(M,j),1n<<BigInt(M)),bias=mul(p,div(D,a)),y=div(N,D);
  E=add(E,mul(bias,y));E2=add(E2,mul(bias,sq(y)));raw=add(raw,mul(bias,q(1)));
  tail=add(tail,mul(p,div(sq(sub(D,a)),mul(a,D))));two=add(two,mul(p,sq(sub(D,a))));
 }
 assert.deepEqual(raw,q(1));assert.deepEqual(E,r);assert.deepEqual(sub(E2,sq(r)),mul(sq(r),tail));
 assert.ok(cmp(tail,div(two,mul(a,N)))<=0n);assert.deepEqual(two,div(q((w-u)**2,4),q(M)));
 assert.ok(cmp(sub(E2,sq(r)),div(mul(two,N),mul(a,sq(a))))<=0n);
 count+=6;
}
// Joint base with equal Haar analog marginals but anticorrelated slots kills D fluctuation.
for(let i=1;i<=20;i++)for(let j=i+1;j<=25;j++){
 const pos=[q(i),q(j)],a=q(i+j,2);
 assert.deepEqual(plus(pos.map(D=>mul(q(1,2),div(D,a)))),q(1));
 assert.deepEqual(div(add(pos[0],pos[1]),q(2)),a);count+=2;
}
// Disjoint active directions, known exterior marginal and exact law of total variance.
for(let u=-4;u<=4;u++)for(let v=-4;v<=4;v++)for(let a=1;a<=4;a++)for(let b=1;b<=4;b++){
 const rs=[q(u,10),q(v,10)],ds=[q(a,10),q(b,10)],mu=div(plus(rs),q(2));
 const obs=rs.flatMap((r,i)=>[sub(r,ds[i]),add(r,ds[i])]);
 const global=div(plus(obs.map(x=>sq(sub(x,mu)))),q(4));
 const Evar=div(plus(ds.map(sq)),q(2)), ext=div(plus(rs.map(r=>sq(sub(r,mu)))),q(2));
 assert.deepEqual(global,add(ext,Evar));
 const B=q(a-b,3),n=q(7),factor=div(q(2),mul(n,sub(n,q(1))));
 const V=s=>add(div(mul(q(4),mul(s,sq(mul(B,mu)))),n),mul(factor,sq(mul(B,s))));
 const delta=sub(V(global),V(ext)),H=add(div(mul(q(4),sq(mul(B,mu))),n),mul(q(2),mul(factor,sq(B))));
 assert.ok(cmp(delta,q(0))>=0n&&cmp(delta,mul(H,Evar))<=0n);count+=2;
}
// Exact pointwise optimizer inequality: alpha=(nu c) m*² for interior optima.
for(let cost=1;cost<=12;cost++)for(let nu=1;nu<=5;nu++)for(let m=1;m<=10;m++)for(let test=1;test<=18;test++){
 const b=q(cost*nu), alpha=mul(b,q(m*m));
 const f=k=>add(div(alpha,q(k)),mul(b,q(k)));
 assert.ok(cmp(f(test),f(m))>=0n);count++;
}
console.log(count+" exact exterior-lift, covariance and allocation checks");
