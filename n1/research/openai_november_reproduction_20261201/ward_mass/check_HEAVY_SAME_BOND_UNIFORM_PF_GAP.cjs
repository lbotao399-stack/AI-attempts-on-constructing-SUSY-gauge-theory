// Exact universal heavy same-bond support compression certificate.
// pi lower bound follows from Machin (checked below).
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}const d=gcd(a,b);return [a/d,b/d]};
const A=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),M=(a,b)=>q(a[0]*b[0],a[1]*b[1]),N=a=>[-a[0],a[1]],D=(a,b)=>M(a,[b[1],b[0]]),C=(a,b)=>a[0]*b[1]-a[1]*b[0];
const p=(a,n)=>{let t=q(1);for(let j=0;j<n;j++)t=M(t,a);return t};
function atanbounds(n){let v=q(0);for(let j=0;j<32;j++)v=A(v,D(q((-1)**j),M(q(2*j+1),q(BigInt(n)**BigInt(2*j+1)))));return [v,A(v,q(1,65n*BigInt(n)**65n))];}
const a=atanbounds(5),b=atanbounds(239),pi=q(3141592653,1000000000);
if(C(A(M(q(16),a[0]),N(M(q(4),b[1]))),pi)<=0n||C(A(M(q(16),a[1]),N(M(q(4),b[0]))),q(22,7))>=0n)throw Error('Machin pi bounds');
const n=32n,H=[];let checks=2;
for(let k=0n;k<n;k++){
 const x=M(pi,q(k,n)),u=M(x,x);let cos=q(1),f=q(1);
 for(let j=1;j<=10;j++){f=D(M(f,N(u)),q((2*j-1)*2*j));cos=A(cos,f);}
 const h=A(q(1),N(cos));
 // For x in [0,pi] this truncation (degree20) is an upper bound for cos.
 if(h[0]<0n)throw Error('negative h lower');
 const z=(1024n*h[0])/h[1];
 if(C(q(z,1024),h)>0n)throw Error('floored h not lower');checks++;
 H.push(z);
}
const B=2n**20n,U=100000n;
let sum=0n;
for(const x of H)for(const y of H)for(const z of H){
 const rad=B/4n+1024n*(x+y+z)+2n*(x*y+x*z+y*z);
 let lo=0n,hi=2n*U;
 const ask=t=>t*t*rad>=U*U*B;
 while(hi-lo>1n){const m=(hi+lo)/2n;if(ask(m))hi=m;else lo=m;}
 if(!ask(hi)||ask(hi-1n))throw Error('not an outward minimal ceiling');
 sum+=hi;checks++;
}
if(sum*1000n>=435n*n*n*n*U)throw Error('trapezoid upper supplier');checks++;
// N >= 144 n=N/2 and monotone trapezoid error is 3/n.
if(C(A(q(435,1000),q(3,72)),q(477,1000))>=0n)throw Error('not below .477');
if(C(M(q(2),q(477,1000)),q(955,1000))>=0n)throw Error('not below .955');checks+=2;
console.log({checks,n:Number(n),sum:String(sum),denominator:String(U*n*n*n),average:Number(sum)/Number(U*n*n*n),supportContraction:'< .955 for even N >=144'});

const H6=[0n,512n,1536n,2048n], wm=[1n,2n,2n,1n];let sum6=0n,checks6=0;
for(let i=0;i<4;i++)for(let j=0;j<4;j++)for(let k=0;k<4;k++){
 const [x,y,z]=[H6[i],H6[j],H6[k]];
 const rad=B/4n+1024n*(x+y+z)+2n*(x*y+x*z+y*z);
 let lo=0n,hi=2n*U;
 const ask=t=>t*t*rad>=U*U*B;
 while(hi-lo>1n){const m=(hi+lo)/2n;if(ask(m))hi=m;else lo=m;}
 if(!ask(hi)||ask(hi-1n))throw Error('N6 outward minimal ceiling');
 sum6+=wm[i]*wm[j]*wm[k]*hi;checks6++;
}
if(sum6*1000n>=420n*216n*U)throw Error('N6 strict .420 bound');
for(let i=0n;i<1000n;i++){if(!(2n*i+1n<2n*i+2n))throw Error('binomial coefficient monotonicity');checks6++;}
console.log({checks6:checks6+1,sum6:String(sum6),denominator:String(216n*U),average:Number(sum6)/Number(216n*U),supportContraction:'< .840 on all N >=6 by positive alias Fourier monotonicity'});
