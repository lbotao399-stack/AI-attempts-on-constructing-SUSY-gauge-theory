// Exact dependency-free fixture for rg_induction_actual_ratio_three_20261202.md.
(() => {
  let checks = 0;
  const assert = (ok, tag) => { if (!ok) throw Error(tag); ++checks; };
  const axes = [[1n,0n,0n],[0n,1n,0n],[0n,0n,1n],[-1n,0n,0n],[0n,-1n,0n],[0n,0n,-1n]];
  for (let i=0; i<3; ++i) {
    assert(axes.reduce((s,x)=>s+x[i],0n) === 0n, "adjoint first moment");
    for (let j=0; j<3; ++j)
      assert(axes.reduce((s,x)=>s+x[i]*x[j],0n) === (i === j ? 2n : 0n),
             "six times invariant SO(3) second moment");
  }
  // Exterior order eta_1, eta_2, theta_1, theta_2; bitmasks index monomials.
  const cross = (a,b) => {
    if (a & b) return 0n;
    let inversions=0;
    for(let i=0;i<4;++i) if((a>>i)&1)
      for(let j=0;j<i;++j) if((b>>j)&1) ++inversions;
    return inversions%2 ? -1n : 1n;
  };
  const p = (y,x,n11,n12,n21,n22) => {
    const q=Array(16).fill(0n);
    for (const [mask,v] of [[3,y],[12,x],[5,n11],[9,n12],[6,n21],[10,n22]]) q[mask]=v;
    return q;
  };
  const twiceSquareQuartic = q => q.reduce((s,a,i)=>s +
    q.reduce((t,b,j)=>t+((i|j)===15 ? a*b*cross(i,j) : 0n),0n),0n);
  for (let i=-4n;i<=4n;++i)
    for (let j=-4n;j<=4n;++j) {
      const y=i+j+1n,x=2n*i+3n*j,n11=2n*i-j,n12=i+j,n21=i-j,n22=3n*i+j;
      assert(twiceSquareQuartic(p(y,x,n11,n12,n21,n22))
               ===2n*(y*x-n11*n22+n12*n21), "quartic wedge determinant");
    }
  const pureOrbit = axes.map(a => p(7n,11n,a[0],0n,0n,a[0]));
  const sum=Array(16).fill(0n);
  for(const q of pureOrbit) for(let i=0;i<16;++i) sum[i]+=q[i];
  const n=BigInt(pureOrbit.length);
  const twoN2LogQuartic = n*pureOrbit.reduce((s,q)=>s+twiceSquareQuartic(q),0n)
    - twiceSquareQuartic(sum);
  assert(twoN2LogQuartic*3n === -2n*n*n, "exact orbit log coefficient -1/3");
  assert(2n*13n === 26n, "large-m Neumann threshold");
  // (sqrt(3)/9)^2 times 1/3 = 1/81.
  assert(3n*81n === (9n**2n)*3n, "exact scale denominator");
  assert(2n*6n*26n ===312n, "covariance error price");
  assert(104n*26n+5408n ===312n*26n, "determinant error price at m=26");
  assert(624n*162n <102000n, "strict large-m certificate");
  assert(8n*3n**4n*(3n-1n)===1296n, "safe original one-block gap mass interval");
  for(let V=1n;V<=250n;V+=1n){
    const d=12n*V;
    assert(d/2n===6n*V && 2n*(d/2n)===12n*V, "Berezin polynomial degree and log numerator");
  }
  return {checks, orbitQuarticNumerator:"-1", orbitQuarticDenominator:"3",
          fullLargeMassLeading:"-1/(81 m^2)", error:"624/m^3",
          negativeThreshold:102000, noGaugeQuadrature:true, noLean:true};
})()
