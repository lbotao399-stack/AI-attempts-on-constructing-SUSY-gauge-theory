# C07: mass-adaptive matched annulus in the actual thermal cap (12:12)

Keep the exact conditional radial thermal gauge law \(\mu\) on \((0,R)\), \(c_K\theta^2/R^3\le m(\theta)\le C_K\theta^2/R^3\), with \(R=K\beta^{-1/2}\le1\), and the unchanged conditional angular collar law. For sufficiently small fixed \(0<\epsilon<\epsilon_K\), there is a unique interval \([a,b]\) of radial mass \(1-\epsilon\) whose renormalized conditional \(\nu\) matches the full \(\cot\theta\) mean. Its removed inner probability and outer probability satisfy
\[
 v=\mu((0,a))\asymp_K\epsilon^{3/2},\qquad
 \mu((b,R))=\epsilon-v\asymp_K\epsilon .
\]
Consequently \(a\asymp_K R\sqrt\epsilon,\ R-b\asymp_K R\epsilon\).

Proof: in uniform CDF coordinate \(u\), set \(G(u)=R\cot F^{-1}(u)\). The average over a moving interval of probability \(1-\epsilon\) strictly decreases with its left endpoint \(v\in[0,\epsilon]\), and the two extremes strictly bracket the full mean \(\bar G\). This proves existence and uniqueness. At the root the integral of \(G-\bar G\) over the deleted intervals vanishes. Density comparability gives \(G(u)-\bar G\asymp_K u^{-1/3}\) for small \(u\). At the right endpoint, \(\bar G-G(1)\) is bounded above and below by strictly positive \(K\)-uniform constants: \(|G|\le C_K u^{-1/3}\) gives the upper bound, and \(-d(R\cot(Rt))/dt\ge1\) together with the radial CDF Lipschitz bound gives the lower bound by integrating \(u\le1/2\). The density lower bound for radii near \(R\) makes the inverse CDF uniformly Lipschitz near the right endpoint after scaling by \(R\); hence \(\bar G-G(u)\asymp_K1\) for \(1-\epsilon<u<1\). Therefore \(v^{2/3}\asymp_K\epsilon-v\), which gives both probability and endpoint estimates.

With \(\sigma=\mu-\nu\), retain the original positive Green kernel \(K_\epsilon(s)=\sin^2s\int_s^R(\cot s-\cot\theta)d\sigma(\theta)\) defined by matching mass and first \(\cot\) moment. Convex chord comparison in the \(\cot\) coordinate gives positivity. The exact additional bound is
\[
 0\le K_\epsilon(s)/m(s)\le C_K\min\{s^2,\ \epsilon R^2,\ (R-s)^2\}.
\]
Indeed \(|d\sigma/d\mu|=\omega_\epsilon=1_{\rm tails}+\epsilon(1-\epsilon)^{-1}1_{\rm ann}\le1\), so the lower-side representation and \(\cot\theta\le1/\theta\) give \(C_Ks^2\). Integrating \(|\cot\theta|\) against the deleted inner mass is at most \(C_K v^{2/3}/R\); both near-outer deleted mass and the annular term give \(O_K(\epsilon/R)\). The lower-side representation and \(\sin^2s/m(s)\le C_KR^3\) therefore give \(C_K\epsilon R^2\). For \(s\ge R/2\) use the upper-side representation and \(|\cot s-\cot\theta|\le C(\theta-s)/R^2\) to get \(C_K(R-s)^2\). For \(s<R/2\) this last bound follows from the \(s^2\) estimate. These weights are nonasymptotic on the original radial law.

Use the exact angular \(L^1\) inverses from the 11:42 packet on each radius. The complete cap-minus-annulus difference for the original signed \(p\) has absolute bound by the original gauge-cap averages of \(C_K\min\{\theta^2,\epsilon R^2,(R-\theta)^2\}|\Delta p|\) and
\[
 C_K\omega_\epsilon(\theta)\left(\theta^2\delta^3|\nabla^{\tan}p|+
       \theta^4\delta^2|\mathrm{TF}\,\mathrm{Hess}^{\tan}p|\right).
\]
Here \(\delta\) is the same existing angular collar smallness supplier, and the angular law remains the true one or its bounded-comparability Haar form only inside the derivative estimates. Thus the radial Hessian cost is \(O_K(\epsilon\beta^{-1})\) using only the original \(L^1\) norm. For the angular terms use the explicit original tail integrals plus their \(O(\epsilon)\) annular contributions; alternatively, on the same law \(\|\omega_\epsilon\|_{L^q}\le C_q\epsilon^{1/q}\) for \(q\ge1\), so the budgets follow by Hölder if available. No \(\epsilon\) gain for arbitrary unweighted \(L^1\) angular suppliers concentrated on the changing tails is asserted. Add or subtract the full derivative budget from the signed annular average, without division by the Pfaffian or source, and integrate over original exterior with cap weight. This yields a configurable sign-transfer test, not a proof of the native annular margin or complementary exterior.

A rational harmonic comparison fixture (not the native law) uses \(m=3\theta^2,\cot\theta\leadsto1/\theta,R=1\). Put \(t=a/b,\ b=(1+t)/(1+t+t^2)\); then \(b^2-a^2=b^3-a^3\) is exact moment matching. 9,576 BigInt assertions check the positive \(s^2,\epsilon,(1-s)^2\)-bounds, endpoint rates, and matching on parametric rational fixtures.

```js
const a=(x,y)=>[x[0]*y[1]+y[0]*x[1],x[1]*y[1]],n=x=>[-x[0],x[1]],s=(x,y)=>a(x,n(y)),m=(x,y)=>[x[0]*y[0],x[1]*y[1]],d=(x,y)=>m(x,[y[1],y[0]]),lt=(x,y)=>x[0]*y[1]<y[0]*x[1],c=x=>[BigInt(x),1n], sq=x=>m(x,x),cu=x=>m(x,sq(x));
let count=0, check=x=>{if(!x)throw Error('assert '+count);count++};
for(let j=1n;j<=24n;j++){
 let t=[j,100n], b=d(a(c(1),t),a(a(c(1),t),sq(t))), f=m(t,b),mu=s(cu(b),cu(f)), eps=s(c(1),mu);
 check(s(s(sq(b),sq(f)),mu)[0]===0n);
 check(!lt(sq(f),d(eps,c(4)))&&!lt(eps,sq(f)));
 check(!lt(s(c(1),b),d(eps,c(8)))&&!lt(eps,s(c(1),b)));
 for(let i=1n;i<100n;i++){
  let x=[i,100n],primitive=y=>s(m([3n,2n],sq(y)),d(cu(y),x));
  let integral=primitive(x);
  if(lt(f,x)) integral=s(integral,d(s(primitive(lt(b,x)?b:x),primitive(f)),mu));
  let k=d(integral,c(3));
  check(!lt(k,c(0)));check(!lt(sq(x),k));check(!lt(eps,k));check(!lt(sq(s(c(1),x)),k));
 }
}
console.log(count);
```

The uniform radial gain has the optimal ε order for this construction: at s=a/2 the lower-side representation sees only μ on (0,s). Restricting θ<s/2, use cot θ−cot s ≥ c/θ and m(θ)≥cθ²/R³ to get Kε(s)/m(s)≥c_K s² ≍ εR². This does not assert a lower bound for any given signed coefficient’s Hessian effect.
