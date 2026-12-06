# Ward: same-law thermal-chart transfer for undivided marks

Retain the actual one-link conditional on the other links in the 14:12 note. Its Wilson staple pole has polar coordinate \(x=1-\cos\theta\), Haar radial density proportional to \(J(x)=\sqrt{x(2-x)}\), and original collar \(W(x,\omega)\). Up to a positive normalization the law is \(d\mu=W e^{-\beta\kappa x}J(x)\,dx\,d\omega\), with \(\kappa\) in a fixed positive compact interval. All admissible marked fields use \(\theta\le\theta_{\rm cap}<\pi/2\); the gradient is comparable to \(\theta\). Fix the original incident margin \(b>0\). Let \(p\) be any original undivided real signed current or source mark, absolute-continuous along the radial paths below; at zeros use the inequality for \(|p|\) from absolute continuity of \(p\), never divide by it. For \(\beta\ge\beta_b\), \(a>0\) small and \(A>0\),
\[
\begin{split}
 \int_{\mathcal C_b,\,|g|\le a/\sqrt\beta}|p|\,d\mu
 &\le C_b a^3\int |p|\,d\mu
  +C_b a\beta^{-1/2}\int_{\theta\le\beta^{-1/2}}|\partial_\theta p|\,d\mu,\\
 \int_{\mathcal C_b,\,|g|\ge A/\sqrt\beta}|p|\,d\mu
 &\le C_b e^{-c_b A^2}\int|p|\,d\mu
   +\frac{C_b}{A\sqrt\beta}
       \int_{\theta\ge c A/\sqrt\beta}|\partial_\theta p|\,d\mu .
\end{split}
\]
Constants are uniform in volume and exterior on the original collar. Here \(\mathcal C_b\) may include the other link's incident factors, but the proof only requires the changed link's factors to obey that margin. With a second link apply each bound separately and sum, integrating the exterior of each conditioning in the original law. No absolute current is changed to a vacuum source and no fermionic tilt is silently replaced.

**Small gradient.** If the marked set is nonempty then, exactly as in 14:12, the whole native polar ball \(0\le\theta\le R=\beta^{-1/2}\) has incident factors at least \(b/2\), uniformly in angular directions. On this ball the unnormalized radial density is comparable to \(\theta^2d\theta\), at each fixed direction. Every small point has \(\theta\le\delta=CaR\le R/2\). Along its direction average the pointwise inequality
\[
 |p(\theta)|\le |p(v)|+\int_\theta^v|\partial_s p(s)|\,ds
\]
over \(R/2\le v\le R\) against the actual radial conditional restricted to this annulus. The annulus has radial mass at least \(c_b R^3\) and the small radial mass is at most \(C_b\delta^3\); this gives the first term. For the second term enlarge the integration in \(s\) to \([\theta,R]\) and apply Fubini. Its coefficient against the actual weighted radial derivative is at most \(C_b\min(s,\delta)^3/s^2\le C_b\delta\). Angular integration is in the actual joint measure; normalization cancels.

**Large gradient.** For each source point use the same \(x\)-radial routing as 14:12, with the one-parameter map \(x_t=x-t\min(x,\delta_b)/2\), \(0\le t\le1\). The native incident factors are at least \(b/2\) everywhere along the segment by fixed collar smoothness. The map is injective with \(dx_t/dx\ge1/2\) and \(x/2\le x_t\le x\). Its Haar Jacobian is at least \(1/(2\sqrt2)\), because \(2-x_t\ge2-x\). The action comparison is \(x-x_t\ge t\delta_b x/2\ge t\delta_b x_t/2\). The endpoint \(p(x_1)\) contributes \(C_b e^{-c_b A^2}\int|p|\), as in 14:12. For the difference along the path use \(|d\theta_t/dt|=\min(x,\delta_b)/(2\sqrt{x_t(2-x_t)})\le C\sqrt{x_t}\). Change variables to \(y=x_t\) in the derivative integral for each \(t\), keeping the original density. Every image obeys \(y\ge c A^2/\beta\), so
\[
 \int_0^1 C_b\sqrt y\,e^{-c_b t\beta y}\,dt\le \frac{C_b}{\beta\sqrt y}
 \le\frac{C_b}{A\sqrt\beta}.
\]
The same support yields \(\theta(y)\ge cA/\sqrt\beta\). This proves the derivative term without a supremum or a generic source-law estimate.

For any physical current normalization \(W_i\ne0\), divide only after averaging. A sufficient quantitative transfer is thus bounded original absolute mark / \(|W_i|\), controlled *actual* radial derivative integral / \(|W_i|\), plus separate control of the collar-low signed source. Choosing \(a,A\) at fixed thermal margins or slowly varying makes the relevant two gradient tails explicit. These bounds say nothing on their own about the signed two-distance Ward residual, actual current margin, or the original marked collar-low region. No gate or score.

The rational replay tests the Fubini multiplier across small-ball widths and radii, and the transport Jacobian/action/speed inequalities for the true SU(2) coordinate. It is not original-lattice gauge integration.

```js
let checks=0;
function ck(x){if(!x)throw Error("assertion "+checks);checks++;}
const min=(x,y)=>x<y?x:y;
for(let d=2n;d<=64n;d++)for(let a=1n;a<=d/2n;a++)
 for(let s=1n;s<=d;s++)ck(min(a,s)**3n<=a*s*s);
for(let d=2n;d<=23n;d++)for(let x=1n;x<=d;x++)
 for(let a=1n;a<=d;a++)for(let t=0n;t<=d;t++){
  // S=2d², x physical = X/S, x_t=Y/S.
  const S=2n*d*d,X=2n*d*x,Y=X-t*min(x,a);
  ck(2n*Y>=X&&Y<=X);
  ck(2n*Y*(2n*S-Y)>=X*(2n*S-X)); // J_t²/J² >= 1/2
  ck((X-Y)*2n*d*d>=t*a*Y); // x-x_t >= (t/d)(a/d)x_t/2
  // speed² = (min(x,a)/d)²/[4 (Y/S)(2-Y/S)] <= y
  ck(min(x,a)**2n*S**3n<=4n*d*d*Y*Y*(2n*S-Y));
 }
console.log(checks);
```

Exact replay: 366,200 assertions passed.

## No-loss action-gap-bias cost for the actual paired Ward wedge

Use the same independent native histories as in the fixed-action criterion. Set \(K(U,V)=\tau_t(U)\tau_u(V)-\tau_u(U)\tau_t(V)\) with complete raw Ward marks. Apply the proof to \(p=(E_U-E_V)K(U,V)\) while conditioning on \(V\) and the unchanged links of \(U\), then integrate in the true product law. The baseline terms are directly proportional to \(\int|E_U-E_V||K|\), not to a product of absolute current ratios. The derivative decomposes as
\[
 |\partial_\theta p|\le |E_U-E_V||\partial_\theta K|+\kappa\sin\theta\,|K|.
\]
The first term uses exactly the derivative budgets above with the original gap weight. For the second, \(\kappa\sin s\le C s\) makes the small radial multiplier
\(\min(s,\delta)^3/s^2\cdot s\le\delta^2\), hence its coefficient is \(C_b a^2/\beta\), with \(|K|\) integrated over \(\theta\le R\). On the large tail the same argument before replacing \(\sqrt y\) uses \(\sin\theta(y)\le C\sqrt y\), giving
\[
 \int_0^1 C_b y e^{-c_b t\beta y}\,dt \le C_b/\beta
\]
and keeping \(|K|\) restricted to the actual target radius \(\theta\ge cA/\sqrt\beta\). The same applies to exceptions of \(V\) by exchanging histories. This retains the determinant cancellation in the exact two-distance common-profile control, even when individual literal marks have extensive, signed cancellations.
