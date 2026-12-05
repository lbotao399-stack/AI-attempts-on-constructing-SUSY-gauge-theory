// Exact rational replay of two-trace and variance improvements, pointwise in the integral.
const g=(a,b)=>b?g(b,a%b):a<0n?-a:a;
function q(a,b=1){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}if(!b)throw Error("zero");const t=g(a,b);return[a/t,b/t];}
const p=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]), n=a=>[-a[0],a[1]],s=(a,b)=>p(a,n(b)),m=(a,b)=>q(a[0]*b[0],a[1]*b[1]),d=(a,b)=>q(a[0]*b[1],a[1]*b[0]),k=(a,b)=>a[0]*b[1]-a[1]*b[0];
const o=q(1),z=q(0),sum=a=>a.reduce(p,z),sq=x=>m(x,x);
let seed=9,checks=0;const rn=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%23};
for(let c=0;c<150;c++){
 const vv=Array.from({length:c%8+2},()=>q(1+rn(),1+rn())),d0=q(rn()+1,rn()+1),A=sum(vv),ss=vv.map(v=>d(o,p(o,m(d0,v)))),ww=vv.map(v=>d(v,A));
 const u=sum(ss.map((v,i)=>m(v,ww[i]))),vf=s(sum(ss.map((v,i)=>m(sq(v),ww[i]))),sq(u)),a0=d(o,p(o,d(m(d0,A),q(vv.length))));
 if(k(u,a0)>0n)throw Error("prior AMGM hierarchy");checks++;
 for(let j=1;j<16;j++){const t=q(j,16),f=x=>d(x,p(t,m(s(o,t),x)));
 const ev=sum(ss.map((v,i)=>m(ww[i],f(v))));
 if(k(ev,s(f(u),m(m(t,s(o,t)),vf)))>0n)throw Error("strong Jensen");
 if(k(f(u),f(a0))>0n)throw Error("monotone");checks+=2;}
}
console.log({checks,systems:150});
