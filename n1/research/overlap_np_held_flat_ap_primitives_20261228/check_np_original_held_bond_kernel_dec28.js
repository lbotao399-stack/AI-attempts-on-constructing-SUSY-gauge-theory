// Certified one-bond normalizer for the literal held conditional density.
// tau=beta*kappa supplied as a positive real interval; no actual physical beta
// or stiffness manifest is substituted by the arithmetic regression examples.
const buf=new ArrayBuffer(8),dv=new DataView(buf);
function up(x){if(Number.isNaN(x)||x===Infinity)return x;if(x===0)return Number.MIN_VALUE;dv.setFloat64(0,x);let b=dv.getBigUint64(0);dv.setBigUint64(0,x>0?b+1n:b-1n);return dv.getFloat64(0)}
const dn=x=>-up(-x);const I=x=>[x,x],A=(x,y)=>[dn(x[0]+y[0]),up(x[1]+y[1])],N=x=>[-x[1],-x[0]],S=(x,y)=>A(x,N(y));
function M(x,y){let z=[x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1]];return [dn(Math.min(...z)),up(Math.max(...z))]}
function D(x,y){if(y[0]<=0&&y[1]>=0)throw Error("division interval meets zero");return M(x,[dn(1/y[1]),up(1/y[0])])}
function sq(x){if(x[0]>=0)return [Math.max(0,dn(x[0]*x[0])),up(x[1]*x[1])];if(x[1]<=0)return sq(N(x));return [0,up(Math.max(x[0]*x[0],x[1]*x[1]))]}
function sqrtI(x){if(x[0]<0)throw Error("sqrt negative");let a=Math.sqrt(x[0]),b=Math.sqrt(x[1]);if(a>0)while(up(a*a)>x[0])a=dn(a);while(dn(b*b)<x[1])b=up(b);return [a,b]}
function pow(x,n){let y=I(1);while(n){if(n%2)y=M(y,x);n=Math.floor(n/2);if(n)x=sq(x)}return y}
function ataninverse(k){let x=D(I(1),I(k)),xx=sq(x),term=x,y=I(0);for(let j=0;j<30;j++){y=A(y,j%2?N(D(term,I(2*j+1))):D(term,I(2*j+1)));term=M(term,xx)}let e=up(term[1]/61);return A(y,[-e,e])}
const PI=S(M(I(16),ataninverse(5)),M(I(4),ataninverse(239)));
// sin/cos Taylor, |x|<=4. Bound omitted alternating term via interval recurrence.
function trig(x,cos){const xx=sq(x);if(Math.max(Math.abs(x[0]),Math.abs(x[1]))>4)throw Error("outside trig domain");let term=cos?I(1):x,y=term;
 for(let j=1;j<=28;j++){const a=cos?2*j-1:2*j,b=a+1;term=D(M(N(term),xx),I(a*b));y=A(y,term)}
 const a=cos?57:58,b=a+1;const next=D(M(N(term),xx),I(a*b));const e=up(Math.max(Math.abs(next[0]),Math.abs(next[1])));return A(y,[-e,e]);
}
const sin=x=>trig(x,false),cos=x=>trig(x,true);

function expNegPoint(x){if(x<0||!Number.isFinite(x))throw Error("positive finite x");if(x===0)return I(1);let k=0,y=x;while(y>.5){y/=2;k++}let t=I(1),z=t;
 for(let j=1;j<=34;j++){t=D(M(N(t),I(y)),I(j));z=A(z,t)}
 const v=D(M(N(t),I(y)),I(35)),e=up(Math.max(Math.abs(v[0]),Math.abs(v[1])));z=A(z,[-e,e]);z=[Math.max(0,z[0]),Math.min(1,z[1])];
 while(k--){z=sq(z);z=[Math.max(0,z[0]),Math.min(1,z[1])]}return z}
function expNeg(x){if(x[0]<0)throw Error("negative exponent magnitude");return [expNegPoint(x[1])[0],expNegPoint(x[0])[1]]}
function zSeries(tau){if(tau[0]<0||tau[1]>100)throw Error("series fixture tau range");if(tau[1]===0)return I(1);let a=I(1),sum=a,b=D(sq(tau),I(4));
 for(let n=1;n<10000;n++){a=D(M(a,b),I(n*(n+1)));sum=A(sum,a);const r=D(b,I((n+1)*(n+2)));
  if(r[1]<.5&&a[1]<1e-16*sum[0]){const tail=D(M(a,r),S(I(1),r));return M(expNeg(tau),A(sum,[0,Math.max(0,tail[1])]))}
 }throw Error("series did not reach certificate")}
function zAngular(tau,n){if(tau[0]<0)throw Error("tau positive");let z=I(0);
 // midpoint values at exact dyadic u: integrand 2 sin²(pi*u) exp[-tau(1−cos(pi*u))].
 for(let j=0;j<n;j++){const t=M(PI,I((j+.5)/n));const s=sq(sin(t)),c=cos(t),v=S(I(1),c),x=M(tau,[Math.max(0,v[0]),Math.max(0,v[1])]);const w=expNeg([Math.max(0,x[0]),Math.max(0,x[1])]);z=A(z,M(s,w))}
 z=M(z,I(2/n)); // Lipschitz in u of entire integrand <= 2*pi*(2+tau_hi).
 const e=up(up(PI[1]*up(2+tau[1]))/(2*n));return A(z,[-e,e]);
}
function kernelAtIdentity(tau){let z=zSeries(tau);if(z[0]<=0)throw Error("normalizer uncertain");return {tau,Z:z,density:D(I(1),z),logFirst:I(0),logSecond:N(tau)};}
for(const tau of [I(0),I(1),I(10)]){const k=kernelAtIdentity(tau),a=zAngular(tau,4096);if(k.Z[1]<a[0]||a[1]<k.Z[0])throw Error("series/angular disjoint");console.log(JSON.stringify({...k,angularCross:a}));}
