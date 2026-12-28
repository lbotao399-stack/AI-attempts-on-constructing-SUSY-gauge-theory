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

// Positive derivative series for C=e^tau Z. Endpoint-directed numerator
// and denominator intervals; only regression tau=0,1,10 below.
function Cder(t,k){
 if(t===0)return I(k===0?1:k===1?0:1/4);
 let a=k===0?I(1):k===1?D(I(t),I(4)):I(1/4),j=k===0?0:1,s=a; // C1 leading t/4, C2 leading 1/4
 for(let n=0;n<10000;n++){
  let r=D(sq(I(t)),I(4*(j+1)*(j+2)));
  for(let i=0;i<k;i++)r=M(r,D(I(2*j+2-i),I(2*j-i)));
  if(r[1]<.5&&a[1]<1e-16*s[0]){
   let tail=D(M(a,r),S(I(1),r));return A(s,[0,tail[1]]);
  }
  a=M(a,r);s=A(s,a);j++;
 }
 throw Error("C derivative tail not enclosed");
}
function moments(t){let c=Cder(t,0),m=D(Cder(t,1),c),v=D(Cder(t,2),c),b=D(S(M(I(4),v),I(1)),I(3));return {m,v,b}}
function priceVariance(t,a){let {m,b}=moments(t),bb=pow(b,4);return A(D(S(I(1),bb),I(4)),M(S(bb,pow(m,8)),sq(a)))}
for(let t of [0,1,10]){let z=moments(t);console.log(JSON.stringify({tau:t,...z,varianceAtFlat:priceVariance(t,I(1)),varianceAtTraceZero:priceVariance(t,I(0))}))}
// Exact BigInt fixture of all 24 clover loop second moments. Axis-symmetric
// rational quaternion ensemble is ONLY a test of the member formulas, not
// the original central density or a substituted value of tau.
function mul(x,y){let [a,b,c,d]=x,[e,f,g,h]=y;return [a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e]}
const cj=x=>[x[0],-x[1],-x[2],-x[3]],dot=(x,y)=>x.slice(1).reduce((s,v,i)=>s+v*y[i+1],0n),zero=()=>[0n,0n,0n,0n],sum=(x,y)=>x.map((v,i)=>v+y[i]),unit=[1n,0n,0n,0n];
const noises=[[5n,0n,0n,0n]];for(let j=1;j<4;j++)for(let s of [-4n,4n]){let x=[3n,0n,0n,0n];x[j]=s;noises.push(x)}
function premul(pos,dir){let h=dir+3;for(let i=0;i<4;i++)h=h*7+pos[i]+4;let q=[3n,0n,0n,0n];q[1+h%3]=(h%2?4n:-4n);return q}
const loops=[];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(let s of [-1,1])for(let t of [-1,1]){
 let pos=[0,0,0,0],edges=[];
 for(let [dir,sign] of [[i,s],[j,t],[i,-s],[j,-t]]){
  let b=pos.slice();if(sign<0)b[dir]--;let key=dir+":"+b.join(",");edges.push({key,sign,q:premul(b,dir)});pos[dir]+=sign
 }
 loops.push({i,j,s,t,edges});
}
function Q(loop,ns){let x=unit;for(let i=0;i<4;i++){let e=loop.edges[i],q=ns?mul(ns[i],e.q):e.q;x=mul(x,e.sign<0?cj(q):q)}return x}
for(let p of loops){
 p.pred=Q(p);p.first=zero();p.sq=0n;p.by=Array.from({length:4},()=>Array.from({length:7},zero));
 for(let n=0;n<2401;n++){
  let k=n,idx=[];for(let j=0;j<4;j++){idx.push(k%7);k=Math.floor(k/7)}
  let x=Q(p,idx.map(i=>noises[i]));p.first=sum(p.first,x);p.sq+=x[0]*x[0];
  for(let j=0;j<4;j++)p.by[j][idx[j]]=sum(p.by[j][idx[j]],x);
 }
 for(let i=0;i<4;i++)if(p.first[i]!==23n**4n*p.pred[i])throw Error("first");
 // denominator 7^4 5^16; b=47/175, a=pred[0]/5^4
 let lhs=4n*p.sq*175n**4n*5n**8n;
 let rhs=7n**4n*5n**16n*(175n**4n*5n**8n+47n**4n*(4n*p.pred[0]**2n-5n**8n));
 if(lhs!==rhs)throw Error("trace square");
}
function col(p,edge,k){let ns=Array.from({length:4},()=>unit);let n=zero();n[k]=1n;ns[edge]=n;return Q(p,ns)} // shared basis numerator, denominator 5^4
let shared=0,disjoint=0,diag=0;
for(let a=0;a<24;a++)for(let c=a;c<24;c++){
 let p=loops[a],q=loops[c];if(a===c){diag++;continue}
 let match=[];for(let i=0;i<4;i++)for(let j=0;j<4;j++)if(p.edges[i].key===q.edges[j].key)match.push([i,j]);
 if(match.length===0){if(dot(p.first,q.first)!==23n**8n*dot(p.pred,q.pred))throw Error("independent");disjoint++;continue}
 if(match.length!==1)throw Error("unexpected overlap");shared++;let [i,j]=match[0],exact=0n,rhs=0n;
 for(let k=0;k<7;k++)exact+=dot(p.by[i][k],q.by[j][k]);
 for(let k=0;k<4;k++)rhs+=[79n,32n,32n,32n][k]*dot(col(p,i,k),col(q,j,k));
 if(exact!==23n**6n*rhs)throw Error("shared");
 let radial=143n*dot(p.pred,q.pred)+96n*BigInt(p.edges[i].sign*q.edges[j].sign)*p.pred[0]*q.pred[0];
 if(rhs!==radial)throw Error("general radial simplification");
}
console.log("PASS",diag,shared,disjoint,"loop pairs; exact four-noise sum per plaquette");
