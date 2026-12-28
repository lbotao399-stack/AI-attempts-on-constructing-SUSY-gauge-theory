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

// Pure finite arithmetic fixture of the exact two-record source evaluator;
// no selected physical beta/prior or gauge ensemble is substituted.
function expI(x){let f=t=>t>=0?D(I(1),expNegPoint(t)):expNegPoint(-t);return [f(x[0])[0],f(x[1])[1]]}
const vectors=[[5,0,0,0],[3,4,0,0],[-3,0,4,0],[0,0,0,-5]].map(q=>q.map(v=>D(I(v),I(5))));
const states=[{prior:1,tag:[[0,1],[1,2]]},{prior:3,tag:[[2,3],[3,1]]}];
let tests=0;
function build(tau){
 let rows=[];
 for(let st of states){let den=st.tag.reduce((s,e)=>s+e[1],0);
  for(let [x,a] of st.tag)for(let [y,b] of st.tag){
   let ew=expI(M(I(tau),vectors[x][0]));
   let w=M(I(st.prior),M(D(I(a*b),I(den*den)),ew)); // U=I; common e^-tau/Z cancels
   rows.push({w,q:vectors[y],same:vectors[x]})
  }}
 let F=rows.reduce((z,r)=>A(z,r.w),I(0));
 function G(z){let g=I(0);for(let r of rows){let t=I(0);for(let j=0;j<4;j++)t=A(t,M(z[j],r.q[j]));g=A(g,M(r.w,expI(t)))}return g}
 return {F,G,rows};
}
function sinhI(h){return D(S(expI(h),expI(N(h))),I(2))}
const testIndices=[[0],[0,1],[1,1],[0,0,0],[0,0,1,1],[2,2,0,0,1,1],[0,0,0,0,1,1,1,1],[0,1,2,3,0,1,2,3]];
for(let t of [1,10]){
 let {F,G,rows}=build(t),same=I(0),ind=I(0);
 for(let r of rows){same=A(same,M(r.w,r.same[0]));ind=A(ind,M(r.w,r.q[0]))}
 const e1=D(same,F),e2=D(ind,F);if(!(e1[1]<e2[0]||e2[1]<e1[0]))throw Error("fixture cannot distinguish records");
 const h=1/8,H=I(h),sh=D(sinhI(H),H);
 for(let ids of testIndices){
  let k=ids.length,sumI=I(0),exact=I(0),product=I(0);
  for(let n=0;n<(1<<k);n++){
   let z=[0,0,0,0],sgn=1;
   for(let j=0;j<k;j++){let q=n>>j&1?1:-1;sgn*=q;z[ids[j]]+=q*h}
   sumI=A(sumI,M(I(sgn),G(z.map(I))));
  }
  const fd=D(D(sumI,I((2*h)**k)),F);
  for(let r of rows){
   let a=I(1),b=I(1);
   for(let i of ids){a=M(a,r.q[i]);b=M(b,D(sinhI(M(H,r.q[i])),H))}
   exact=A(exact,M(r.w,a));product=A(product,M(r.w,b));
  }
  const want=D(exact,F),prod=D(product,F),err=S(pow(sh,k),I(1)),diff=S(fd,want);
  if(fd[1]<prod[0]||prod[1]<fd[0])throw Error("central product identity");
  if(Math.max(Math.abs(diff[0]),Math.abs(diff[1]))>err[1])throw Error("finite difference bound");
  tests++;
 }
 console.log("tau",t,"same record mean0",JSON.stringify(e1),"independent record mean0",JSON.stringify(e2));
}
console.log("PASS",tests,"directed finite derivative fixtures; degree up to8, repeated coordinates included.");
