
"use strict";
let n=0; const check=(x)=>{if(!x)throw Error("fixture "+n); n++};
function bits(x,i){return (x>>i)&1}
const m=4, M=1<<m, F=[{s:[0,1],w:[0,2,3,5]},{s:[1,2],w:[1,1,1,2]},{s:[0,2,3],w:[1,2,1,1,3,2,1,1]}];
function factor(f,x){return f.w[f.s.reduce((a,i,j)=>a+(bits(x,i)<<j),0)]}
const W=x=>F.reduce((a,f)=>a*factor(f,x),1);
const labels=[];
for(let x=0;x<M;x++)for(let y=0;y<M;y++){
 const k=F.map(f=>{
  const support=f.s.reduce((a,i)=>a|(1<<i),0); let b=1e9;
  for(let t=0;t<M;t++)if(!(t&~support))b=Math.min(b,factor(f,x^((x^y)&t))*factor(f,y^((x^y)&t)));
  return [b,factor(f,x)*factor(f,y)-b,support]
 });
 let sum=0;
 for(let mask=0;mask<1<<F.length;mask++){
  let weight=1; const comp=Array.from({length:m},(_,i)=>1<<i);
  for(let j=0;j<F.length;j++){
   let [b,op,S]=k[j]; weight*=bits(mask,j)?op:b;
   if(bits(mask,j)){let U=0;for(let i=0;i<m;i++)if(bits(S,i))U|=comp[i];for(let i=0;i<m;i++)if(bits(U,i))comp[i]=U}
  }
  sum+=weight;
  labels.push({x,y,mask,weight,comp});
 }
 check(sum===W(x)*W(y));
}
for(const l of labels)for(const S of l.comp){
 const t=(l.x^l.y)&S;
 const z=labels[((l.x^t)*M+(l.y^t))*(1<<F.length)+l.mask];
 check(z.weight===l.weight);
}
const funcs=[
 x=>bits(x,0), x=>bits(x,3),x=>3*bits(x,1)*bits(x,2)-bits(x,3),
 x=>bits(x,0)*bits(x,1)*bits(x,3)-2*bits(x,2),x=>(x%7)-4
];
for(const f of funcs)for(const h of funcs){
 const osc=(fun,x,y,i,s)=>{let a=0;for(let t=0;t<M;t++){
  const z=x^((x^y)&t);
  a=Math.max(a,Math.abs(fun(z)-fun(z^((x^y)&(1<<i)))));
 }return a};
 let lhs=0,rhs=0;
 for(const {x,y,weight,comp} of labels){
  lhs+=weight*(f(x)-f(y))*(h(x)-h(y));
  for(let i=0;i<m;i++)for(let j=0;j<m;j++)if(bits(comp[i],j))rhs+=weight*osc(f,x,y,i)*osc(h,x,y,j)
 }
 check(Math.abs(lhs)<=rhs)
}
// Weighted l1 extension from a strict admissible subset with holes.
const D=[2,5,7,13], d=(x,y)=>D.reduce((a,b,i)=>a+(bits(x^y,i)?b:0),0);
const admitted=Array.from({length:M},(_,x)=>x).filter(x=>W(x)>0);
for(const b of admitted){
 const fun=x=>Math.min(d(x,b),8)-3;
 const E=x=>Math.min(...admitted.map(y=>fun(y)+d(x,y)));
 for(const x of admitted)check(E(x)===fun(x));
 for(let x=0;x<M;x++)for(let y=0;y<M;y++)check(Math.abs(E(x)-E(y))<=d(x,y));
}
// Exact noncommuting two-endpoint inverse identity, rational via 2x2 BigInts.
const m2=(A,B)=>Array.from({length:4},(_,i)=>A[i&2]*B[i&1]+A[(i&2)+1]*B[(i&1)+2]);
const sub=(A,B)=>A.map((a,i)=>a-B[i]), scale=(A,s)=>A.map(a=>a*s);
const adj=([a,b,c,d])=>[d,-b,-c,a],det=([a,b,c,d])=>a*d-b*c;
for(let a=2n;a<13n;a++)for(let b=-2n;b<4n;b++)for(let c=-2n;c<4n;c++)for(let d=3n;d<8n;d++){
 const U=[a,b,c,d],V=[a+2n,c-1n,b,d+1n];
 if(det(U)===0n||det(V)===0n)continue;
 const R=sub(scale(adj(U),det(V)),scale(adj(V),det(U)));
 const S=m2(m2(adj(U),sub(V,U)),adj(V));
 check(R.every((q,i)=>q===S[i]));
}
function sign(x,y){let par=0;for(let i=0;i<m;i++)for(let j=0;j<i;j++)if(bits(x,i)&&bits(y,j))par^=1;return par?-1n:1n}
for(let a=0n;a<31n;a++)for(let b=0n;b<17n;b++){
 const A=[a,b,a+b,a-2n*b,2n*a-3n*b,3n*a+5n*b];
 const P=[3,5,9,6,10,12]; let two=0n;
 for(let i=0;i<6;i++)for(let j=0;j<6;j++)if(!(P[i]&P[j]))two+=sign(P[i],P[j])*A[i]*A[j];
 check(two===2n*(A[0]*A[5]-A[1]*A[4]+A[2]*A[3]))
}
globalThis.fixtureChecks=n;

console.log(globalThis.fixtureChecks);
