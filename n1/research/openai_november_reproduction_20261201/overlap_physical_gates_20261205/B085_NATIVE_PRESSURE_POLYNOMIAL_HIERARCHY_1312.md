# B08.5: native integer-moment hierarchy and replicated pressure refinement

Use the original pressure tilt \(\nu_\mu=wP_\mu/Z_\mu\); take one \(s_i\) per skew pair and \(q_i=\mu^{p}/(s_i^{p}+\mu^p)\), \(p=2k\). Conditional on the same gauge history use independent auxiliary Bernoulli(q_i) and \(N\) their sum. The exact factorial moment \(m_j=\mathbb E\binom Nj=\mathbb E_{\nu_\mu}e_j(q)\) is a source insertion at positive auxiliary filter scale, not a product of independently integrated gauge histories. Since \((P_0/P_\mu)^p=\Pr(N=0\mid U)\), any polynomial minorant of \(1_{\{N=0\}}\) gives a lower bound on \(Z_0/Z_\mu\).

Suppose \(N\le M\), and only its first \(m\le M\) factorial moments are used. The best nonnegative lower certificate (including the zero polynomial) from degree at most \(m\) is the maximum of zero and the expectations of the following products \(\prod_{r\in R}(1-N/r)\):
* for odd \(m=2j+1\), \(R=\{1,a_1,a_1+1,\ldots,a_j,a_j+1\}\) with \(2\le a_1\), disjoint ordered pairs, and \(a_j+1\le M\) (for \(m=1\) just \(R=\{1\}\));
* for even \(m=2j\), \(R=\{1,a_1,a_1+1,\ldots,a_{j-1},a_{j-1}+1,M\}\), same pattern but all pairs strictly before \(M\) (for \(m=2\) just \(\{1,M\}\)).

Proof: any polynomial minorant of positive expectation has \(f(0)>0\); normalize to \(f(0)=1\) to improve the expectation. The resulting LP in \(m\) remaining coefficients is feasible (e.g. \(1-N\) for \(m\ge1\)), its objective is bounded by \(\Pr(N=0)\), and it is pointed since a direction giving zero at every positive integer and at zero is identically zero by degree. It therefore attains its optimum at a vertex. An active-set vertex requires \(m\) independent active integer evaluations; with \(M\ge m\) Vandermonde gives independence, so they are precisely \(m\) distinct simple roots. The normalized product sign is positive to the left of the first root, negative immediately after, then alternates. Thus the first root is 1, each positive interior gap must be between consecutive integers, and when the degree is even the final root must be \(M\). Conversely these conditions suffice for the desired inequality at every integer. For selected pairs with bounded thresholds, lower certificates for odd degree are independent of the number of skew pairs; for fixed cutoff and optimized certificate use the actual known \(M\). Conditional optimization over an original coarse history yields the average of the conditional optima by pointwise inequality; no history replacement.

Exact separation: a synthetic Poisson-binomial mixture with \(N=0,4,8\) of weights \(1/9,4/9,4/9\) (Bernoulli probabilities \(0\) or \(1\), \(M=9\)) has best normalized cubic expectation \(-11/63\) at pair \(7,8\), and yields zero after allowing the zero polynomial. The quintic with roots \(1,4,5,8,9\) gives \(1/9\), its exact target for this mixture. The strict separation persists for nearby Bernoulli probabilities in the open interval. These examples do not assert actual clustered zero sectors in the original gauge theory.

## Improve the probability target itself with same-history replicas

Put \(x(U)=\prod_i(1-q_i)\in[0,1]\) and \(\xi=1/p\). At each field,
\[
 x^\xi=x\sum_{j\ge0}\frac{(1-\xi)_j}{j!}(1-x)^j
\]
by the positive binomial series, extended by zero at \(x=0\). The expectation of its degree-\((R+1)\) partial polynomial in \(x\) is a monotone lower bound on the actual \(Z_0/Z_\mu\), not just \(\Pr(N=0)\). The coefficients obey \((1-\xi)_j/j!\le(j+1)^{-\xi}\) from \(\log(1-\xi/l)\le-\xi/l\) and the harmonic sum, so the uniform truncation error is at most \((R+2)^{-\xi}\) by the geometric sum after multiplying by \(x\). The first correction is \(\mathbb E x+(1-\xi)(\mathbb E x-\mathbb E x^2)\). Every \(x^j\) is the probability of \(j\) empty conditional Bernoulli replicas on the *same original gauge history*; do not use independently gauge-averaged powers. To turn the identity into a physical test, certify the required native tilted replicated or factorial moments. None are estimated physically here.

Exact integer replay classifies all vertex root sets for \(1\le M\le15\) and \(1\le m\le\min(M,7)\), and checks the explicit separation. It is an algebra fixture, not a physical gauge integration.

```js
const prod=(ns,n)=>ns.reduce((s,r)=>s*(BigInt(r)-BigInt(n)),1n);
let checks=0,vertices=0;
const ck=x=>{if(!x)throw Error(checks);checks++;};
function* subsets(M,k,a=1,h=[]){if(!k){yield h;return}for(let i=a;i<=M-k+1;i++)yield* subsets(M,k-1,i+1,[...h,i]);}
for(let M=1;M<=15;M++)for(let m=1;m<=Math.min(M,7);m++)for(const r of subsets(M,m)){
 const feasible=Array.from({length:M},(_,j)=>j+1).every(n=>prod(r,n)<=0n);
 const predicted=r[0]===1 && (m%2||r[m-1]===M) && r.filter((_,i)=>i%2===1&&i<m-1).every(a=>r[r.indexOf(a)+1]===a+1);
 ck(feasible===Boolean(predicted));if(feasible)vertices++;
}
for(let a=2;a<=8;a++){const r=[1,a,a+1],den=prod(r,0);ck(63n*(den+4n*prod(r,4)+4n*prod(r,8))<=(-11n)*9n*den);}
const r=[1,4,5,8,9];ck(prod(r,4)===0n&&prod(r,8)===0n&&prod(r,0)>0n);
console.log({checks,vertices});
```
