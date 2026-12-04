// Exact two-arc transfer models: identical every diagonal clock, opposite orientations.
const g=(a,b)=>b?g(b,a%b):a<0n?-a:a;
const R=(a,b=1n)=>{a=BigInt(a); b=BigInt(b);if(b<0n){a=-a;b=-b;}const h=g(a,b);return [a/h,b/h];};
const add=([a,b],[c,d])=>R(a*d+b*c,b*d),neg=([a,b])=>R(-a,b),sub=(a,b)=>add(a,neg(b));
const mul=([a,b],[c,d])=>R(a*c,b*d),div=([a,b],[c,d])=>R(a*d,b*c);
const pow=([a,b],n)=>n<0?pow([b,a],-n):R(a**BigInt(n),b**BigInt(n));
const ar=R(1,2), br=R(1023,1024), N=36,t=12,r=pow(ar,N-2*t),s=pow(br,N-2*t);
const U=[[R(1),R(0)],[R(0),R(0)]],V=[[R(5,16),R(-5,2)],[R(-5,2),R(20)]];
const M=(i,k,e,eta)=>{const f=i===0?U:V, z=i===0?V:U;
 const base=add(mul(pow(ar,k-t),f[e[0]][e[1]]),mul(mul(r,pow(ar,t-k)),z[e[0]][e[1]]));
 const coeff=R(e[0]===e[1]?3:3*eta);
 const extra=mul(coeff,div(add(pow(br,k-t),mul(s,pow(br,t-k))),add(R(1),s)));
 return add(base,extra);
};
let checks=0;
for(let i=0;i<2;i++)for(let k=0;k<=N;k++)for(let y=0;y<2;y++){
 const a=M(i,k,[y,y],-1),b=M(i,k,[y,y],1),refl=M(1-i,N-k,[y,y],1);
 if(sub(a,b)[0]||sub(a,refl)[0])throw Error("diagonal equality or adjunction");
 checks+=2;
}
const data=eta=>{
 const p=(i,k)=>[M(i,k,[0,0],eta),M(i,k,[1,1],eta),mul(R(2),M(i,k,[0,1],eta))].reduce(add);
 const dl=(i,k)=>sub(M(i,k,[0,0],eta),M(i,k,[1,1],eta));
 const slope=F=>i=>mul(R(1,2),sub(F(i,t+1),F(i,t-1)));
 const q=i=>neg(slope(p)(i)),dp=neg(slope(dl)(0)),dm=slope(dl)(1);
 const P=neg(add(mul(q(0),dm),mul(q(1),dp)));
 const d=add(mul(p(1,t),add(q(0),dp)),mul(p(0,t),sub(q(1),dm)));
 if(P[0]>=0n)throw Error("P not negative");
 return [P,d];
};
const a=data(-1),b=data(1);
if(sub(a[1],R(19))[0]<=0n||sub(b[1],R(-1))[0]>=0n)throw Error("orientation flip");
console.log(checks+4+" exact finite diagonal, reversal and opposite-orientation checks",
 [a,b].map(v=>v.map(([x,y])=>Number(x)/Number(y))));
