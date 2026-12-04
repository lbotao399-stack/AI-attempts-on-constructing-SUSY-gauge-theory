# Exact two-link Wilson block update at strong staples

Fix the actual exterior of two neighboring spatial links in one temporal line, with all gauge and seam multipliers as in WARD_NATIVE_GENERIC_HARMONIC_APPLICATION. The positive conditional of this two-link block is exactly
\[
  d\pi(q,r)\ \propto\ \exp(h\cdot q+k\cdot r+J q\cdot O r)\,d\sigma(q)d\sigma(r).
\]
Here \(h,k\in\mathbb R^4\) include every exterior staple, \(J\ge0\) is the shared temporal face weight, \(O\in O(4)\) is its actual fixed transport, and \(\sigma\) is normalized quaternion Haar. A block across the seam retains its actual \(O\). This applies to the pure-Wilson sampling law in the native anneal; all undivided oriented Majorana Pfaffian and contacts are still evaluated on the output, not included in this positive conditional or replaced by a divided cofactor. A block with multiple shared factors only qualifies if their sum has the displayed form.

## Single-tangent proposal, exact for any staples

Rotate the second link by \(r'=Or\); put \(k'=Ok\), \(K=|k'|\), \(x=\widehat{k'}\cdot q\), and \(t(x)=K^2+J^2+2JKx\). The normalizer of a quaternion von Mises–Fisher (vMF) distribution with field \(w\) is \(Z(|w|^2)\), where
\[
 Z(t)=\sum_{n\ge0}\frac{(t/4)^n}{n!(n+1)!}.
\]
This follows by integrating the exponential series term by term using normalized spherical fourth and higher moments. The first-link marginal is \(e^{h\cdot q}Z(t(x))\). Conditional on \(q\), the native second-link distribution is vMF with field \(k'+Jq\) in the rotated coordinates. Rotate the output back by \(O^T\).

Let \(L(t)=\log Z(t)\). The positive series gives \(L'(t)=E_t[1/(4(n+2))]\) where \(n\) has discrete weights proportional to \((t/4)^n/[n!(n+1)!]\). For \(t>0\), its derivative is the covariance of that decreasing function with \(n\), divided by \(t\); consequently \(L''\le0\), including at zero by analyticity. Also \(L''\ge-(L')^2\ge-1/64\) because \(Z''\ge0\), and for \(t>0\),
\[
 L''(t)=\frac{\operatorname{Var}_{\sqrt t}(z)}{4t}
        -\frac{E_{\sqrt t}[z]}{4t^{3/2}}
 \ge -\frac{1}{4t^{3/2}},\qquad z=q\cdot\widehat w.
\]
The subscript denotes the vMF field strength \(\sqrt{t}\). Thus choose an arbitrary computable \(u\in[-1,1]\), use the tentative tangent field
\[
  b=h+2JKL'(t(u))\,\widehat{k'},
\]
draw \(q\) from the vMF with field \(b\), and accept it with probability \(\exp[L(t(x))-L(t(u))-L'(t(u))(t(x)-t(u))]\). Concavity makes this a valid exact probability; it uses the original site fields. After acceptance draw the second link as above. Axes with \(K=0\) or \(J=0\) need no correction; any zero vMF field is uniform Haar. Fixed verified chart-computable fields use positive series and fresh lazy independent uniforms, with exact comparisons almost surely terminating. For input bounds \(|k'|\) more favorable on the other site one may choose the elimination direction accordingly.

## Quantitative non-low-staple acceptance

Put \(C=(JK)^2/[2(K-J)^3]\) when \(K>J\). The log acceptance is at least \(-C(x-u)^2\) by the preceding curvature bound, so average acceptance is at least \(\exp[-C E_b(x-u)^2]\) by Jensen. A global fallback uses \(C=(JK)^2/32\), valid through \(t=0\). Both can be minimized when available. To compute the tighter expectation, write \(B=|b|>0\), \(c=(b/B)\cdot\widehat{k'}\), and \(y=q\cdot b/B\). Then
\[
 E_b(x-u)^2
 = c^2 E_b y^2+\frac{1-c^2}{3}E_b(1-y^2)-2uc E_b y+u^2.
\]
The residual transverse coordinate is uniform on \(S^2\) conditional on \(y\), with second moment \(1/3\). The first two vMF moments come from differentiating the same positive series with respect to the field strength.

As one explicit high-staple regime, assume \(K\ge4\beta\), \(|h|\ge4\beta\), \(0\le J\le\beta\), and the angle between \(h\) and \(k'\) at most \(\pi/6\). Choose \(u=c(u)\). The angle hypotheses ensure \(b\ne0\); \(c(u)\) is continuous and nonincreasing because the tangent coefficient decreases in \(u\), while the projection direction cosine increases in that coefficient. Thus the equation has a unique solution in \([-1,1]\), with exact computability by bisection (a residual bound on approximate \(u\) also suffices for the exact sampler). We have \(B\ge|h|\) and \(1-c^2\le1/4\). The law of \(1-y\) is Gamma of shape \(3/2\), rate \(B\), tilted by the nonincreasing factor \(\sqrt{1-(1-y)/2}\,1_{0\le1-y\le2}\). Hence \(E(1-y)^2\le15/(4B^2)\) by covariance with this tilt. The identity \(B E(1-y^2)=3 E y\) follows from a single integration by parts of \(e^{By}(1-y^2)^{3/2}\). Therefore
\[
 C E_b(x-u)^2\le \frac{5}{72\beta}+\frac1{54}.
\]
At the prescribed \(N=36\), \(\beta=4\log36>14\), this proves block acceptance above \(0.976\). The branch is measured from the actual frozen exterior and is distinct from the low-total-staple full-line proposal; it has not been shown typical in the original weighted ensemble.

For practical strong vMF draws, draw \(d=1-y\) from that Gamma law and accept with the same tilt. Its acceptance is at least \(1-3/(4B)\) by \(\sqrt{1-d/2}\,1_{[0,2]}(d)\ge1-d/2\) for all \(d\ge0\). Choose a uniform \(S^2\) direction for the transverse quaternion coordinates. For small fields one may directly propose Haar and reject with \(e^{B(y-1)}\); irrational envelopes can use enclosing evaluations. In particular the algorithm has two one-site vMF draws plus bounded outer attempts in the stated strong aligned branch and uses no large cyclic matrix or angular grid. For intermediate and anti-aligned fields the exact sampler still works, but the strong branch's numerical acceptance cannot be claimed.

Alternating such true two-link conditional blocks (and blocks moving any other necessary links) preserves the native positive Wilson law at each annealing stage, given their true exterior. To infer a speedup or adequate variance of the original signed marked average one must measure coverage and autocorrelation under its original path law. This does not prove either full-lattice mixing or the integrated Ward sign.

The companion checker replays 16,839 exact rational tests of the spherical moments, monotone logarithmic derivative via a pair-sum covariance, strong-staple constants and the exact vMF Gamma envelope. It does not time a physical sampler or estimate how frequently the branch occurs.
