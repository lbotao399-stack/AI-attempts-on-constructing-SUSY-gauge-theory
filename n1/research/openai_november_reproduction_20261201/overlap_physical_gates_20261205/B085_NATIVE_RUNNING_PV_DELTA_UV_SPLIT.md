# Running hard regulator and deterministic UV suppression (scope limited)

In the bounded local hard-factor construction, improve the global unary log oscillation from a crude resolvent-square δ⁻² estimate to δ⁻¹. For two link fields differing only at one link interpolate their finite Chebyshev approximant matrices by \(\mathcal M_s=(1-s)(D_l+W)+s(D_l'+W')+\delta I\). This is an algebraic accretive bridge with \(\operatorname{Re}\mathcal M_s\succeq\delta I\), not a substituted gauge history. Uniform \(\operatorname{Tr}\)-norm one-link bound is \(C_0\) before shifting. Thus
\[
 |\partial_s \log|\det\mathcal M_s|^{1/2}|
 \le \tfrac12\|\mathcal M_s^{-1}\|\,\|\partial_s\mathcal M_s\|_1
 \le C_0/(2\delta).
\]
Approximate the exact log once by the finite-range trace series to uniform error o(1) **on the full proxy domain**, using its global accretivity. This gives local hard factor log oscillation \(B_0\le C_0/(2\delta)+o(1)\); each actual exterior-conditioned unary term has precisely this same bound because all other conditioned factors cancel when changing that link. If \(\delta_N=C_\delta/\log N\) with large fixed \(C_\delta\), then \(B_0\le\alpha\log N\) for any specified fixed \(\alpha>0\) by taking \(C_\delta\) large. Geometric trace-log truncation now needs \(O(\delta_N^{-2}\log N)=O(\log^3 N)\) degree for arbitrary polynomial accuracy, compatible with \(O(N^\epsilon\log^3 N)\) total range. For local comparison with the genuine admitted overlap at \(\delta_N\), additionally pay at most \(\delta_N^{-1}\) for the norm error using the same accretive path; the smooth Chebyshev approximation can meet this strengthened polynomial tolerance.

Hence the Wilson-minorized noncentral proxy maintains mixing on a thinned column as long as \(nN^{-\alpha}/(1+\beta)\) grows faster than \(\log N\); choose \(\epsilon+\alpha<1\). Low Hoeffding cutoff now has \(m\asymp nN^{-\alpha}/(1+\beta)\), **not** \(n/(1+\beta)\). The proved \(\log^{-3}\) one-link sufficient pressure via influence with bounded oscillation does not automatically transfer to this varying oscillation proxy. No derivative cost is erased by using this construction.

Independently, on the actual epsilon-regularized differential identity with \(B=M^\dagger M\), let \(\Pi_h=1_{[s^2,\infty)}(B)\) for any fixed s>0. Since \(B_\delta-B=2\delta\operatorname{Re}M+\delta^2I\preceq C\delta I\) for bounded M and \(\delta\le1\),
\[
 0\le K=B^{-1}-B_\delta^{-1}
  \le B^{-1}(B_\delta-B)B^{-1}\le C\delta B^{-2}.
\]
The middle inequality follows by conjugation to \(I-(I+X)^{-1}\le X\) for positive X. With left singular high projection \(\widehat\Pi_h\), \(H=M K M^\dagger\) therefore has high diagonal compression \(\widehat\Pi_h H\widehat\Pi_h\preceq C\delta s^{-2}\widehat\Pi_h\), while right high compression of K is \(\preceq C\delta s^{-4}\Pi_h\). The exact paired-defect pin estimate with both high projections consequently costs \(O_s(\delta)\) at the derivative amplitude. This does not discard low/mixed terms or imply suppressed hard explicit contact \(\delta B_\delta^{-1}\) without its own projected bound. It identifies a deterministic hard-only contribution on the actual field, leaving the genuine low/mixed signed source pressure.
