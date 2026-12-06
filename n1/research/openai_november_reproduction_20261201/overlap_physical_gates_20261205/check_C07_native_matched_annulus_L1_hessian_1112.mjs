// Exact discrete signed-measure replay: matched annular mass and cotangent-moment algebra.
let count=0; const assert=x=>{if(!x)throw Error("check "+count);count++};
const P=x=>x>0n?x:0n;
for(let t=1n;t<=48n;t++){
  // x=cot(theta) increasing here, with two outer and three central atoms.
  const x=[1n+t%3n, 5n+t%5n, 11n+t%7n, 21n+t%9n, 33n+t%11n];
  const center=[t%3n+1n,t%7n+1n,t%11n+1n];
  const span=x[4]-x[0], total=center.reduce((y,z)=>y+z,0n);
  const m=center.reduce((y,z,k)=>y+z*x[k+1],0n);
  const mu=[x[4]*total-m,...center.map(v=>v*span),m-x[0]*total];
  const nu=mu.map((y,j)=>j===0||j===4?0n:2n*y);
  const sig=mu.map((y,j)=>y-nu[j]);
  assert(mu.every(z=>z>0n));
  assert(sig.reduce((a,b)=>a+b,0n)===0n);
  assert(sig.reduce((a,b,j)=>a+b*x[j],0n)===0n);
  assert(nu.reduce((a,b)=>a+b,0n)===2n*mu.slice(1,4).reduce((a,b)=>a+b,0n));
  for(let h=0n;h<=2n*(x[4]+2n);h++){
    const hi=sig.reduce((a,b,j)=>a+b*P(2n*x[j]-h),0n);
    const lo=sig.reduce((a,b,j)=>a+b*P(h-2n*x[j]),0n);
    assert(hi===lo);
    assert(hi>=0n);
    if(h<=2n*x[0]||h>=2n*x[4])assert(hi===0n);
    const L=x[3]-x[1], left=P(h-2n*x[1]), right=P(h-2n*x[3]);
    // Chord for (h - 2*x)_+ after interchanging sides.
    const fleft=P(2n*x[1]-h),fright=P(2n*x[3]-h);
    assert(left>=0n&&right>=0n);
    for(let j=0;j<5;j++){
      const affine=fleft*(x[3]-x[j])+fright*(x[j]-x[1]);
      assert((L*P(2n*x[j]-h)-affine)*sig[j]>=0n);
    }
  }
}
console.log(count+" exact matched-annulus hinge and chord checks");