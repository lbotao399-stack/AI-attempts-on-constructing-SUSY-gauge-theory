# Volume-free Hessian restoration for a fixed outgoing direction

This sharpens the integrated comparison in [the typical retained gauge note](TYPICAL_RETAINED_GAUGE_HESSIAN_RESTORATION.md) for any single direction chosen independently of the outgoing configuration. Use exactly its incoming history, positive angular input \(\mu_0\), signed restoration error \(\Delta\), and final normalized Haar kernel \(K\), with \(\|\Delta\|_{\rm TV}\le\epsilon<1/4\). Write \(p=K\mu_0,\ r=K\Delta,\ h=K|\Delta|,\ u=r/p,\ v=h/p\), and \(G=\{v\le1/4\}\). Thus \(\int h\le\epsilon\) and \(p(G^c)\le4\epsilon\). There is nothing to prove when \(\epsilon=0\) or \(\kappa=0\).

For a fixed outgoing left-multiplication direction \(A\) with \(\sum_e|A_e|^2=1\), let \(D\) be the directional Haar derivative and \(s=D\log K\) with the incoming history held fixed. The exact quaternion form gives \(|Ds|\le\kappa\) at every output, without any link-count factor. Since \(D\) is divergence free for product Haar and \(K\) is normalized, integration of \(D(Ks^{2j-1})\) gives, for each history,
\[
 \int K s^{2j}=-(2j-1)\int K s^{2j-2}Ds
 \le (2j-1)\kappa\int K s^{2j-2}.
\]
In particular \(\int Ks^2\le\kappa\), and summing the even moments (Gaussian comparison) gives \(\int K\exp(s^2/(4\kappa))\le\sqrt2\). Also \(D^2K=K(s^2+Ds)\), hence \(\int|D^2K|\le2\kappa\). These are bounds for the original outgoing kernel with actual normalized draws; \(s\) need not be pointwise bounded independently of the number of links.

Under the positive history/output law let \(W(V)=\mathbb E(s^2\mid V)\). Then \((Dp/p)^2\le W\), \(|D^2p/p|\le W+\kappa\), and \(\int p\exp(W/(4\kappa))\le\sqrt2\) by conditional Jensen. On \(G\), \(0\le h\le p/4\); using the threshold \(T=4\kappa\log(1/\epsilon)\) yields
\[
 M:=\int_G hW \le \epsilon T+\tfrac14\int p(W-T)_+
          \le\kappa\epsilon[4\log(1/\epsilon)+\sqrt2].
\]
On the defect mixture, the same kernel bounds give \(\int|D^2r|\le2\kappa\epsilon\) and \(\int(Dr)^2/h\le\kappa\epsilon\) by Cauchy–Schwarz on the conditional signed input (zero integrand if \(h=0\)). In particular the quotient rule and Cauchy–Schwarz give
\[
 \int_G p|D^2u|\le3\kappa\epsilon+2(\kappa\epsilon M)^{1/2}+3M,\qquad
 \int_G p|Du|^2\le(\kappa\epsilon+M)/2 .
\]
For the first estimate the four terms from differentiating \(r/p\) cost \(2\kappa\epsilon\), \(2\sqrt{\kappa\epsilon M}\), \(M+\kappa\epsilon\), and \(2M\). For the second, use \((a-b)^2\le2a^2+2b^2\) and \(v^2\le v/4\) on \(G\).

Since \(1+u\ge3/4\) on \(G\), this proves
\[
 \int_G p\,|D^2[-\log(p+r)+\log p]|
    \le 7\kappa\epsilon[1+\sqrt2+4\log(1/\epsilon)].
\]
Here \(D^2\) is the Hessian along the unit exponential path for the product bi-invariant metric. The bound also controls averages over any fixed family of directions with probability weights, not the pointwise operator norm with the direction selected *after* observing \(V\). It does not control a prescribed flat output, a conditioning set with very small probability, coupling or mass derivatives acting on the incoming law, or the physical critical trajectory. The gain is a dimension-free transfer in the integrated fixed-direction estimate, with no need to estimate the nonperturbative positive-law stiffness itself.
