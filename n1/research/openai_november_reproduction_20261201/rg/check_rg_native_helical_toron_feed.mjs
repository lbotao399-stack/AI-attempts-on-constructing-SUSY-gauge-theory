const nz=(a,b)=>b<0n?[-a,-b]:[a,b],gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
const q=(a,b=1)=>{let [x,y]=nz(BigInt(a),BigInt(b));let h=gcd(x,y);return [x/h,y/h]};
const add=([a,b],[c,d])=>q(a*d+b*c,b*d),neg=([a,b])=>[-a,b],sub=(a,b)=>add(a,neg(b)),mul=([a,b],[c,d])=>q(a*c,b*d),inv=([a,b])=>q(b,a);
const m=(a,k)=>mul(a,q(k)),sq=a=>mul(a,a),zero=q(0),one=q(1),eq=([a,b],[c,d])=>a===c&&b===d;
const sum=x=>x.reduce(add,zero),prod=x=>x.reduce(mul,one),cross=(a,b)=>[sub(mul(a[1],b[2]),mul(a[2],b[1])),sub(mul(a[2],b[0]),mul(a[0],b[2])),sub(mul(a[0],b[1]),mul(a[1],b[0]))];
const I=[one,zero,zero,zero], qi=x=>[x[0],...x.slice(1).map(neg)];
const qa=(a,b)=>a.map((x,i)=>add(x,b[i]));
const qm=([a,...u],[b,...v])=>[sub(mul(a,b),sum(u.map((x,i)=>mul(x,v[i])))),...cross(u,v).map((x,i)=>sum([x,mul(a,v[i]),mul(b,u[i])]))];
const sgntr=(n,d)=>q(n*n-d*d,n*n+d*d), st=(n,d)=>q(2*n*d,n*n+d*d),times=(x,k)=>x.map(v=>m(v,k));
const dirs=[0,1,2,3],neighbors=(x,i,h)=>x.map((v,j)=>j===i?v+h:v);
const ny=s=>[[one,zero,zero],[zero,one,zero],[q(-1),zero,zero],[zero,q(-1),zero]][((s%4)+4)%4];
let nPass=0;
for(let i=1;i<=19;i++)for(let j=1;j<=17;j++){
 const c=sgntr(41,i),s=st(41,i),cp=sgntr(37,j),sp=st(37,j);
 const C=neg(m(mul(cp,sp),2)),B=sub(sq(cp),sq(sp)); // cos(k+2φ), sin(k+2φ), k=π/2
 const p=[cp,zero,zero,sp],U=(x,k)=>k===0?[c,...ny(x[1]).map(z=>mul(z,s))]:k===1?p:I;
 const raw=(x,u)=>dirs.filter(i=>i!==u).map(v=>{
  const f=qm(qm(U(x,v),U(neighbors(x,v,1),u)),qi(U(neighbors(x,u,1),v)));
  const b=qm(qm(qi(U(neighbors(x,v,-1),v)),U(neighbors(x,v,-1),u)),U(neighbors(neighbors(x,v,-1),u,1),v));
  return qa(f,b);
 }).reduce(qa,[zero,zero,zero,zero]);
 for(let a=0;a<4;a++)for(let u=0;u<4;u++){
  const w=u===0?[m(c,6),...ny(a).map(n=>mul(n,mul(s,add(q(4),m(C,2)))))]:u===1?qm([sub(q(6),m(mul(sq(s),sub(one,C)),2)),zero,zero,m(mul(sq(s),B),-2)],p):times(I,6);
  if(!raw([0,a,0,0],u).every((x,i)=>eq(x,w[i])))throw Error("oriented helical Wilson staple mismatch");
  nPass++;
 }
 const r=q(i,29),c0=sgntr(31,j),s0=st(31,j);
 const vals=[c0,neg(s0),neg(c0),s0];
 const P=prod(vals.map(x=>sub(add(one,sq(r)),m(mul(r,x),2))));
 const rr=sq(sq(r)),c4=sub(m(sq(sub(sq(c0),sq(s0))),2),one);
 const exp=sub(add(one,sq(rr)),m(mul(rr,c4),2));
 if(!eq(P,exp))throw Error("shifted charge compact product");
 nPass++;
}
if(!eq(mul(q(-1,6),inv(sub(one,sq(q(5,6))))),q(-6,11)))throw Error("accumulated toron");
console.log(nPass+1+" exact Wilson staple, compact sea and toron coefficient checks");