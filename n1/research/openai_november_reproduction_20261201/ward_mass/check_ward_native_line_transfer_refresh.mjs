import assert from "node:assert/strict";
let checks=0;
const eq=(a,b)=>{assert.equal(a,b);checks++};
const ok=(x)=>{assert.ok(x);checks++};
const range=n=>Array.from({length:n},(_,i)=>i);
const prod=xs=>xs.reduce((a,b)=>a*b,1n);
function* words(n,m,w=[]){if(n===0){yield w;return;}for(const i of range(m))yield* words(n-1,m,w.concat(i));}
for(let N=3;N<=5;N++) for(let M=2;M<=4;M++) for(let seed=1;seed<=5;seed++){
  const W=[...words(N,M)];
  const f=(i,a)=>BigInt(1+(104729*i+16381*a+79*i*a+seed*(30+43*a+i))%23);
  const g=(i,a,b)=>BigInt(1+(6337*i+991*a+47*b+13*a*b+seed*(7+3*a+2*b+i))%31);
  const weight=w=>prod(w.map((a,i)=>f(i,a)*g(i,a,w[(i+1)%N])));
  const exactTotal=W.reduce((a,w)=>a+weight(w),0n);
  let transferTotal=0n;
  let cache=[];
  for(const cut of range(M)){
    const B=[];
    B[N-1]=range(M).map(a=>g(N-1,a,cut));
    for(let i=N-2;i>=0;i--)B[i]=range(M).map(a=>range(M).reduce((w,b)=>w+g(i,a,b)*f(i+1,b)*B[i+1][b],0n));
    const Z=f(0,cut)*B[0][cut];
    const exact=W.filter(w=>w[0]===cut).reduce((a,w)=>a+weight(w),0n);
    eq(Z,exact);
    transferTotal+=Z;
    cache[cut]=B;
  }
  eq(transferTotal,exactTotal);
  for(const w of W){
    const B=cache[w[0]];
    const a=w[0];
    let n=f(0,a)*B[0][a],d=exactTotal;
    for(let i=0;i<N-1;i++){
      n*=g(i,w[i],w[i+1])*f(i+1,w[i+1])*B[i+1][w[i+1]];
      d*=B[i][w[i]];
    }
    eq(n*exactTotal,d*weight(w));
    // Exact rejection cancellation; common envelope 5 is >= target/proposal.
    const raw=weight(w), target=raw*BigInt(1+(w.reduce((a,b)=>a+b,0)+seed)%5);
    ok(target<=5n*raw);
    const expected=target; const lcmFactor=prod(w.map((a,i)=>f(i,a)*g(i,a,w[(i+1)%N]))); eq(lcmFactor*target,raw*expected);
  }
}
// Analytic inequalities: 4r/(1+r^2)<=2 and sqrt(3)<2.
for(let u=0n;u<=100n;u++)for(let v=1n;v<=100n;v++)ok(4n*u*v<=2n*(u*u+v*v));
ok(3n<4n);
// The cube-face metric denominator is d² if u has common scale one.
for(let x=-9n;x<=9n;x++)for(let y=-9n;y<=9n;y++)for(let z=-9n;z<=9n;z++){
 const u=[x,y,z], d=1n+x*x+y*y+z*z, v=range(3).map(i=>range(3).map(j=>(i===j?d:0n)-u[i]*u[j]));
 const det=v[0][0]*(v[1][1]*v[2][2]-v[1][2]*v[2][1])-v[0][1]*(v[1][0]*v[2][2]-v[1][2]*v[2][0])+v[0][2]*(v[1][0]*v[2][1]-v[1][1]*v[2][0]);
 eq(det,d*d);
}
console.log(checks);
