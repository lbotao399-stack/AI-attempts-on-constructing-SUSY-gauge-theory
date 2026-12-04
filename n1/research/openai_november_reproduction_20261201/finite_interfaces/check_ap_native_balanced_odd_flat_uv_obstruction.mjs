import assert from 'node:assert/strict';
const q=(n,d=1n)=>[BigInt(n),BigInt(d)];
const plus=([a,b],[c,d])=>q(a*d+b*c,b*d);
const minus=(x,[c,d])=>plus(x,q(-c,d));
const mul=([a,b],[c,d])=>q(a*c,b*d);
const pow=([a,b],n)=>q(a**BigInt(n),b**BigInt(n));
const lt=([a,b],[c,d])=>a*d<b*c;
const le=(a,b)=>!lt(b,a);
let n=0;
const bound=pow(minus(q(1),mul(minus(q(1),pow(q(19,36),3)),minus(q(1,3),pow(q(2,3),35)))),3);
assert(lt(bound,q(3,8))); n++;
for(let N=36;N<=450;N++){
  let pos=0;for(let j=0;j<N;j++)if(4*j<N||4*j>3*N)pos++;
  assert(le(q(pos,N),q(N+2,2*N))); n++;
  assert(le(q(N+2,2*N),q(19,36))); n++;
  for(let s=1;8*s<=N;s++){
    let lo=0; for(let j=0;j<N;j++) if(8*s*Math.min(j,N-j)<N)lo++;
    assert(le(q(lo*s,N),q(3,8)));n++;
    assert(le(q(1,5),q(3*(N-1),100*s)));n++;
    assert(lt(q(1,4000*s),mul(q(5,8),q(3,4000*s))));n++;
  }
}
console.log(n+" exact checks");
for(const m of [-2.605712939/(4*Math.log(36)),-1/2592,0,1/2592]){
  const N=36,k=Array.from({length:N},(_,j)=>2*Math.PI*j/N),c=k.map(Math.cos),s=k.map(x=>Math.sin(x)**2);
  let sum=0;
  for(let i=0;i<N;i++)for(let j=0;j<N;j++)for(let l=0;l<N;l++){
    const M=m+3-c[i]-c[j]-c[l],E=2*Math.asinh(Math.sqrt((M*M+s[i]+s[j]+s[l])/(4*(1+M)))),r=Math.exp(-E);
    sum+=(r+r**(N-1))/(1+r**N);
  }
  const odds=(sum/N**3)**3;
  console.log('fixed-field float',m,odds,1-odds);
}
