// Exact BigInt fixture replay; node check_native_ward_slope_shell.mjs
import assert from "node:assert/strict";

const D = 200n;
let determinantChecks = 0, hingeChecks = 0, decompositionChecks = 0;
for (let e = 1n; e < D/4n; ++e) {
  for (let t = 0n; t <= D; ++t) {
    // Overall denominator D²; epsilon=e/D, r=t/D.
    const direct = t*D - D*D/4n - e*D - t*t;
    const closed = -(t-D/2n)*(t-D/2n) - e*D;
    assert.equal(direct, closed);
    assert(direct < 0n);
    for (const x of [0n,1n]) {
      // Dual lambda=1-r, pivot τ1=1. Objective independently of binary tag.
      const dual = t*x*D - x*D*D + D*D/4n + e*D + (D-t)*(x*D-t);
      assert.equal(dual, -closed);
      assert.equal(0n*t - (-1n)*D, D);
    }
    const diagonal = -D/4n-e, offDiagonal=D/4n-e; // kernel denominator D
    assert.equal(diagonal*((D-t)*(D-t)+t*t)+2n*offDiagonal*t*(D-t),direct*D);
    ++determinantChecks;
  }
}

const mx = (a,b) => a>b ? a:b, mn=(a,b)=>a<b?a:b;
for (let h0=-2n; h0<=2n; h0++) for(let h1=-2n; h1<=2n; h1++)
for(let h2=-2n; h2<=2n; h2++) {
  const h=[h0,h1,h2], cap=[1n,2n,3n];
  for(let budget=0n;budget<=6n;budget++) {
    let primal=null, dual=null;
    for(let i=0n;i<=cap[0];i++) for(let j=0n;j<=cap[1];j++)
    for(let k=0n;k<=cap[2];k++) if(i+j+k===budget) {
      let cost=i*h0+j*h1+k*h2; primal=primal===null?cost:mn(primal,cost);
    }
    for(const cutoff of h){
      const val=cutoff*budget-h.reduce((s,hi,i)=>s+cap[i]*mx(0n,cutoff-hi),0n);
      dual=dual===null ? val:mx(dual,val);
    }
    // Capacity-quantile integral by ascending cost, with exact atom splitting.
    let left=budget, quantile=0n;
    for(const [hi,cap_i] of h.map((v,i)=>[v,cap[i]]).sort((x,y)=>x[0]<y[0]?-1:x[0]>y[0]?1:0)){
      const take=mn(left,cap_i); left-=take; quantile+=take*hi;
    }
    assert.equal(left,0n);
    assert.equal(primal,dual);
    assert.equal(primal,quantile);
    ++hingeChecks;
  }
}
// Two bin budgets use one common likelihood; the independent-history kernel
// must be evaluated as the square of the same marginal, including off diagonals.
for(let a=0n;a<8n;++a) for(let b=0n;b<8n;++b) {
 const c=[[1n,2n],[3n,5n]],w=[a,b], z=[a+3n*b,2n*a+5n*b];
 let n=0n;for(let i=0;i<2;i++)for(let j=0;j<2;j++)n+=w[i]*w[j]*c[i][0]*c[j][1];
 assert.equal(n,z[0]*z[1]);
 ++decompositionChecks;
}
console.log({determinantChecks,hingeChecks,decompositionChecks});
