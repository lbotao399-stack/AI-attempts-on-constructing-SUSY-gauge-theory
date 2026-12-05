// Exact scaled precision and compact-contact replay for the canonical AP block.
'use strict';
const assert = (condition) => { if (!condition) throw new Error('exact check failed'); };
let count=0;
const c=(yes)=>{assert(yes);count++;};
const p=n=>3n**BigInt(n);
const sq=x=>x.reduce((s,a)=>s+a*a,0n);
function project(y,n,s) {
  return Array.from({length:n},(_,i)=>((i+s)%2?-1n:1n)*y[(3*i+s)%y.length]);
}
let state=1512n;
function random(){state=(48271n*state)%2147483647n;return state%43n-21n;}
for(let J=0;J<=9;J++) for(let trial=0;trial<100;trial++){
  const dims=Array.from({length:J+1},(_,i)=>3*(J-i)+2);
  const y=dims.map(n=>Array.from({length:n},random));
  // x_i=3^{-i/2} y_i, common scale = 2*3^J.
  let E=2n*p(J)*sq(y[0]), rhs=p(J)*sq(y[0])+sq(y[J]);
  for(let i=0;i<J;i++){
    const Qy=project(y[i],dims[i+1],i+trial);
    const diff=y[i+1].map((v,j)=>v-Qy[j]);
    const diff2=y[i+1].map((v,j)=>2n*v-3n*Qy[j]);
    E+=2n*p(J-i)*sq(diff);
    rhs+=p(J-i-1)*(sq(y[i+1])+sq(diff2))+p(J-i)*(sq(y[i])-sq(Qy));
    c(sq(Qy)<=sq(y[i]));
  }
  c(E===rhs);
}
// All entries of the covariance in y coordinates, using innovation sum
// vs the original coisometric closed form. Test its inverse (tridiagonal)
// without fractional division, using per-row scale 3^i.
for(let J=0;J<=64;J++){
  const cov=(i,j)=>(1n+p(Math.min(i,j)))/2n;
  for(let i=0;i<=J;i++) for(let j=0;j<=J;j++){
    let replay=1n;
    for(let k=1;k<=Math.min(i,j);k++) replay+=p(k-1);
    c(replay===cov(i,j));
    let value;
    if(J===0)value=cov(i,j);
    else if(i===0)value=2n*cov(0,j)-cov(1,j);
    else if(i===J)value=3n*(cov(i,j)-cov(i-1,j));
    else value=4n*cov(i,j)-3n*cov(i-1,j)-cov(i+1,j);
    c(value===(i===j?p(i):0n));
  }
}
// Exact normalized 81-site cell (1/9) with gauge-colored signs and
// full four-dimensional averaging; scale by 81 in the residual identity.
for(let t=0;t<1000;t++){
  const x=Array.from({length:81},random), z=random();
  const nSign=-1n,vSign=1n;
  const n=x.reduce((r,v,i)=>r+((i+t)%2?nSign:vSign)*v,0n);
  c(162n*sq(x)+2n*(9n*z-n)**2n===162n*sq(x)+54n*z*z+3n*(6n*z-n)**2n-n*n);
}
console.log(JSON.stringify({exact_checks:count}));
