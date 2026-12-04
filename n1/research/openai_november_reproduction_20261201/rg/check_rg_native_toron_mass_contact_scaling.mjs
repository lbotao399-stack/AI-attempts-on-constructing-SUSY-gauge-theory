
const F=(x,y=1n)=>[BigInt(x),BigInt(y)],add=([a,b],[c,d])=>[a*d+b*c,b*d],neg=([a,b])=>[-a,b],sub=(x,y)=>add(x,neg(y)),mul=([a,b],[c,d])=>[a*c,b*d],div=([a,b],[c,d])=>[a*d,b*c],sq=x=>mul(x,x),sum=xs=>xs.reduce(add,F(0));
const check=([a,b],[c,d])=>{if(a*d!==b*c)throw Error('exact algebra');};
let state=47017;
const rnd=()=>state=(Math.imul(state,1664525)+1013904223)>>>0;
for(let i=0;i<4096;i++){
 const m=F((rnd()>>>4)%31-15,100),w=Array.from({length:3},()=>F((rnd()>>>4)%101,50)),W=sum(w),v=sum(w.map(sq)),c=sum([F(1),m,W]),s2=sub(mul(F(2),W),v);
 check(add(sq(sub(c,F(1))),s2),sum([sq(m),mul(F(2),mul(add(F(1),m),W)),sq(W),neg(v)]));
 check(sub(sub(sq(c),F(1)),s2),sum([mul(F(2),m),sq(m),mul(F(2),mul(m,W)),sq(W),v]));
 const a=F(1+(rnd()>>>4)%98,100),t=F((rnd()>>>4)%201-100,100),
       b=sub(F(1),a),vv=sub(F(1),t),den=add(sq(b),mul(F(2),mul(a,vv)));
 check(mul(F(4),add(div(sub(a,t),den),div(F(1),b))),div(mul(F(4),mul(vv,add(F(1),a))),mul(b,den)));
}
console.log('4096 exact rational AP factor and mass-polynomial fixtures passed');

const out=[];const n0=8;
function illustrativeSum(N,nu,Theta){
 let L=0,D=0,T=0,sd=0,sw=0;
 const z=1-Math.cos(Theta), m=N? nu/N**4:0;
 for(let a=-n0;a<n0;a++)for(let b=-n0;b<=n0;b++)for(let c=-n0;c<=n0;c++){
  const k=[2*Math.PI*(a+.5),2*Math.PI*b,2*Math.PI*c], R=Math.hypot(...k),Q=R**4+k.reduce((v,u)=>v+u**4,0);
  if(!N){const A=Math.exp(-R),f=1-A,g=f*f+2*A*z,w=A*(1+A)/(R*f*g);L+=2*Math.log1p(2*A*z/(f*f));sd+=w*(Q/8);sw+=w;continue;}
  const ws=k.map(u=>2*Math.sin(u/(2*N))**2), W=ws.reduce((a,b)=>a+b),W2=ws.reduce((a,b)=>a+b*b,0),C=1+m+W;
  const h=(m*m+2*(1+m)*W+W*W-W2)/(2*C);
  const sh=Math.sqrt(h*(h+2)),kap=Math.log1p(h+sh),A=Math.exp(-N*kap);
  const kapM=(2*m+m*m+2*m*W+W*W+W2)/(2*C*C*sh),f=1-A,g=f*f+2*A*z,w=A*(1+A)/(f*g);
  L+=2*Math.log1p(2*A*z/(f*f));D+=-4*z*w*N**3*kapM;
 }
 return [L,D,sw?(-sd/sw):0,-4*z*sw];
}
const c=illustrativeSum(0,0,Math.PI);
for(const N of [24,48,96,192,384])out.push([N,...illustrativeSum(N,0,Math.PI).slice(0,2),illustrativeSum(N,c[2],Math.PI)[1]]);
console.log(c,out);
