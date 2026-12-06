// Integer replay of ordered product rule and imaginary Taylor parity.
// Labels denote different differentiation times, so noncommuting word order is not discarded.
let checks=0;
const ck=x=>{if(!x)throw Error('check '+checks);checks++};
const n=8,V=1<<n,I=Array.from({length:V},(_,x)=>x);
const bit=(x,j)=>(x>>j)&1;
const sub=(x,f)=>{for(let a=x;;a=(a-1)&x){f(a);if(!a)break;}};
const pc=x=>{let k=0;while(x){x&=x-1;k++;}return k};
const fit=(a,b)=>I.map(i=>{let z=0n;sub(i,s=>z+=a[s]*b[i^s]);return z;});
for(let s=0;s<20;s++){
 const a=I.map(k=>BigInt((s*s+7*k+13*pc(k))%39-19));
 const b=I.map(k=>BigInt((5*s+11*k+k*k)%47-23));
 const c=I.map(k=>BigInt((s*k+3*k*k)%23-11));
 const three=fit(fit(a,b),c), threeR=fit(a,fit(b,c));
 for(let m=0;m<V;m++) {
   let z=0n;let counts=new Map();
   sub(m,u=>sub(m^u,v=>{const w=m^u^v;z+=a[u]*b[v]*c[w];
     const k=[pc(u),pc(v),pc(w)].join(',');counts.set(k,(counts.get(k)??0n)+1n);}));
   ck(z===three[m]);ck(z===threeR[m]);
   const f=k=>{let y=1n;for(let j=2;j<=k;j++)y*=BigInt(j);return y};
   for(const [key,count] of counts){const [u,v,w]=key.split(',').map(Number);ck(count*f(u)*f(v)*f(w)===f(pc(m)));}
 }
}
// Evaluate a representative real polynomial on quaternion-chart complex parameter jets.
const ap=(a,b)=>[a[0]+b[0],a[1]+b[1]];
const mp=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
for(let x=-15;x<=15;x++)for(let y=-15;y<=15;y++)for(let d=0;d<=8;d++){
 let a=[1n,0n], b=[1n,0n], m=0n; const X=BigInt(x),Y=BigInt(y);
 for(let j=0;j<d;j++){a=mp(a,[X,Y]);b=mp(b,[X,-Y]);}
 ck(a[0]===b[0]&&a[1]===-b[1]);ck(Y===0n?a[0]===X**BigInt(d):(a[0]-X**BigInt(d))%(Y*Y)===0n);
}
console.log(checks+' exact ordered Leibniz, coefficient counts, and imaginary Taylor checks');
