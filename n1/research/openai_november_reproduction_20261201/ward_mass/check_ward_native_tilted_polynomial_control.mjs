import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const q=(a,b=1)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}const g=gcd(a,b);return[a/g,b/g]};
const add=([a,b],[c,d])=>q(a*d+b*c,b*d),mul=([a,b],[c,d])=>q(a*c,b*d);
const neg=([a,b])=>[-a,b], sub=(a,b)=>add(a,neg(b)), div=([a,b],[c,d])=>q(a*d,b*c), sq=x=>mul(x,x);
const pow=(x,n)=>{let v=q(1);for(let j=0;j<n;j++)v=mul(v,x);return v};
const ge=(a,b)=>sub(a,b)[0]>=0n;
const plus=a=>a.reduce(add,q(0));
const int=(a,b,k)=>div(sub(pow(b,k+1),pow(a,k+1)),q(k+1));
const D=(a,b)=>{const ks=new Set([...a.keys(),...b.keys()]);return new Map([...ks].map(k=>[k,sub(a.get(k)??q(0),b.get(k)??q(0))]))};
const P=(a,b)=>{const m=new Map();for(const [k,x] of a)for(const [l,y] of b){
 const [i,j]=k.split(',').map(Number),[r,s]=l.split(',').map(Number),n=(i+r)+','+(j+s);
 m.set(n,add(m.get(n)??q(0),mul(x,y)));
}return m;};
const I=(p,[a,b,e,f])=>plus([...p].map(([k,c])=>{
 const [t,z]=k.split(',').map(Number);return mul(c,mul(int(a,b,t+2),int(e,f,z)));
}));
const U=new Map([['0,0',q(1)]]), z=new Map([['0,1',q(1)]]), t=new Map([['1,0',q(1)]]);
let checks=0;
const eq=(a,b)=>{assert.deepEqual(a,b);checks++;};
const ok=a=>{assert.ok(a);checks++;};
for(let n=2;n<=12;n++){
 const cells=Array.from({length:n},(_,i)=>[q(i,n),q(i+1,n),q(-1),q(1)]);
 const M=plus(cells.map(c=>I(U,c)));eq(M,q(2,3));
 for(let k=0;k<=9;k++)for(let l=0;l<=7;l++){
  const p=new Map([[k+','+l,q(1)]]);
  const total=plus(cells.map(c=>I(p,c)));
  eq(total,l%2?q(0):div(q(2),q((k+3)*(l+1))));
 }
 for(let h=1;h<=11;h++){
  const X=new Map([['0,0',q(1)],['0,1',q(10**h)],['1,2',q(-3)]]);
  const F=new Map([['0,0',q(5)],['1,0',q(-4)],['2,0',q(7)]]);
  let exact=q(0),base=q(0),mean=q(0),s2=q(0),upper=q(0);
  for(const c of cells){
   const center=div(add(c[0],c[1]),q(2));
   const value=add(sub(q(5),mul(q(4),center)),mul(q(7),sq(center)));
   const deriv=sub(mul(q(14),center),q(4));
   const T=new Map([['0,0',sub(value,mul(deriv,center))],['1,0',deriv]]);
   const R=P(X,D(F,T)),m=I(U,c),pi=div(m,M);
   exact=add(exact,I(P(X,F),c));base=add(base,I(P(X,T),c));mean=add(mean,I(R,c));
   s2=add(s2,mul(div(m,pi),I(P(R,R),c)));
   const sup=mul(q(4+10**h),q(7,4*n*n));
   upper=add(upper,mul(div(sq(m),pi),sq(sup)));
  }
  eq(exact,add(base,mean));ok(ge(upper,s2));ok(ge(s2,sq(mean)));
  ok(sub(s2,sq(mean))[0]>0n); // same draw product differs from two independent draws.
  const Xodd=P(t,z);
  eq(plus(cells.map(c=>I(P(Xodd,F),c))),q(0));
  eq(plus(cells.map(c=>I(P(D(P(Xodd,F),P(Xodd,F)),U),c))),q(0));
 }
}
console.log(checks+' exact tilted-control and independent-copy assertions');
