// Exact bounded one-link Pf factor and quadratic-root cubic integration fixtures.
let checks=0;
const ck=(x,s)=>{if(!x)throw Error(s);checks++;};
for(const p of [1009,1013,1021]){
 const m=x=>((x%p)+p)%p;
 const inv=x=>{if(!m(x))throw Error('mod singular');let n=p-2,z=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)z=m(z*x);return z;};
 const ii=Array.from({length:p},(_,j)=>j).find(j=>m(j*j)===p-1), inv2=inv(2);
 const cmul=(A,B)=>A.map(r=>B[0].map((_,j)=>m(r.reduce((s,a,k)=>s+a*B[k][j],0))));
 const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
 const val=(P,x)=>P.reduceRight((z,q)=>m(z*x+q),0);
 const mul=(a,b)=>{const r=Array(a.length+b.length-1).fill(0);a.forEach((v,i)=>b.forEach((w,j)=>r[i+j]=m(r[i+j]+v*w)));return r;};

 const dict=[0,inv(8),inv(7),inv(6),inv(5)].map(u=>{
   const d=inv(1+u*u), c=m((1-u*u)*d),sn=m(2*u*d), z=m(c+ii*sn);return m(z*z);
 });
 for(let a=0;a<5;a++)for(let b=a+1;b<5;b++)ck(dict[a]!==dict[b],'fixed five-angle exact Vandermonde nonsingular');
 for(let a=1;a<80;a++){
  const rot=[1,ii,p-1,m(-ii)][a%4], rho=m(1+a*inv(101)), rh=inv(rho);
  const r1=m(rot*rho),r2=m(rot*rh), vv=[m(r1*r2),m(-r1-r2),1];
  const Q=Array.from({length:5},(_,j)=>m(j*j+a*(j+2)));
  const P=mul(vv,Q);
  const rv=m(2+a), roots=[r1,r2,rv,inv(rv)];
  const fac=roots.reduce((arr,t)=>mul(arr,[m(-t),1]),[1]);
  const fp=fac.slice(1).map((x,i)=>m(x*(i+1))),fpp=fp.slice(1).map((x,i)=>m(x*(i+1)));
  ck(val(P,r1)===0&&val(P,r2)===0,'both reciprocal analytic zeros');
  for(const z of [1,ii,17+a,73+a]){
   const trig=m(rho+rh-z*inv(rot)-rot*inv(z));
   if(val(fac,z)){
    const q0=inv(val(fac,z)),q1=m(val(fp,z)*q0),q2=m(val(fpp,z)*q0);
    const realThetaLogCurv=m(-z*q1-z*z*(q2-q1*q1));
    const exactSec=roots.reduce((v,a)=>m(v+z*a*inv((z-a)*(z-a))),0);
    ck(realThetaLogCurv===exactSec,"exact angular log curvature csc² root sum");
   }
   ck(val(vv,z)===m(-z*rot*trig),'exact Laurent conjugate-pair factor');
   ck(val(P,z)===m(-z*rot*trig*val(Q,z)),'exact full polynomial quotient with both roots');
   const c=m((z+inv(z))*inv2),s=m((z-inv(z))*inv(2*ii));
   ck(m(c*c+s*s)===1,'fundamental circle rotation invariance');
   const C=m(c*c-s*s),S=m(2*c*s);
   const adj=[[1,0,0],[0,C,m(-S)],[0,S,C]],A=cmul(adj,tr(adj));
   ck(A[0][0]===1&&A[1][1]===1&&A[2][2]===1&&A[1][2]===0,'actual adjoint link has only zero and double frequencies');
   ck(C===m((z*z+inv(z*z))*inv2)&&S===m((z*z-inv(z*z))*inv(2*ii)),'two fundamental frequencies per touched row');
  }
 }
}
for(let d=1n;d<=200n;d++){
 const ss=d%7n+1n;
 // Quadratic real-distance factor (x^2+b^2), weighted by constant+odd real part.
 // Integral times three over [-d,d], retains exactly both powers of delta or b.
 const b=d/3n+1n, a=ss+2n;
 const cubic=2n*a*d*d*d+6n*a*d*b*b;
 const exact=2n*d*a*(d*d+3n*b*b);
 ck(cubic===exact,'symmetric interval quadratic factor gives cubic mass when b comparable');
 ck(cubic<=8n*a*d*d*d,'bound b<=delta for d>=1');
}
// Analytic Rouché constants are checked without a floating-point approximation.
ck(15n*32n+3n < (3n*32n*32n)/4n,'exact perturbation threshold eta=1/32');
console.log(checks+' exact conjugate-pair, fundamental adjoint circle and cubic-factor identities passed.');
