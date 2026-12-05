# Rank-one Wilson stabilizer Haar: exact small-coset canonical comparison

This is an actual compact Wilson **conditional** angular estimate, not an ambient average. Apply the exact temporal tree and root seam disintegration of ADJOINT_OVERLAP_COMPACT_WILSON_HARMONIC_SEAM_GRAM.md. Here the conditioned spatial fields are a weak static Abelian family in a chosen common Cartan frame, with \(\sup_e\|V_i(x)-I\|\le C/N\) and allowed nonzero spatial curvature, and the conditioned relative wraps \(h_x\) of that disintegration are all I (or carry the same exact aligned seam structure). This is a fixed conditional slice, not a positive ambient-density claim. The seam Gram is \(K=\lambda e_3e_3^T\), \(\kappa=\beta\lambda\). All Wilson and real local collar traces are unchanged by right multiplication of \(\Omega\) by an element commuting with \(e_3\) (each A_e itself commutes), irrespective of the gauge determinant, which is kept separately. For cutoff-uniform pure Wilson estimates either no collar or the unit plateau on this weak seam family is assumed. Fixed original terminal resolution means \(b=N/M_t\), fixed rank r, and \(T_b=c_b^{r/2}\operatorname{Pf}(C[D+tP_b])\), with the actual root \(Q_b\) and canonical \(t=(bc_b)^{-1}\), not raw Schur.

## Exact coset/Stabilizer decomposition

Write \(\Omega=g(n)h\), \(n=R_\Omega e_3\), \(h\in H=U(1)_{e_3}\), using a measurable minimal-rotation section g. Haar is exactly uniform quotient sphere times normalized Haar on H; this follows by disintegrating compact Haar on the homogeneous quotient. With the actual Wilson factor \(e^{\kappa n_3}\), h remains independent Haar and \(\theta=\arccos n_3\) has tail
\[
 \Pr_W(\theta>\theta_*)=
 \frac{e^{-\kappa(1-\cos\theta_*)}-e^{-2\kappa}}{1-e^{-2\kappa}}.
\]
For the weak static nontrivial spatial winding example one can take \(\lambda\gtrsim N\). This tail estimate is for the Wilson base, not the canonical top-tilted coset law.

## Actual spectral gap in a fixed small coset and good AP angles

For any g,h, the same frozen static spatial field with seam holonomy gh can be represented by a time-dependent gauge transformation that spreads the temporal links to \((gh)^{1/N}\). Spatial link norms relative to I stay \(O(1/N)\) under conjugation. Compared with the trivial-link AP Wilson kernel, the genuine Wilson operator thus changes by \(O(1/N)\), uniformly over angular parameters. This gives the fixed Wilson-kernel gap on the physical branch and the fine overlap singular count \(C(1+Ns)^4\) by unitary gauge transformation, sign resolvent perturbation, and actual free AP count. No time Fourier is assumed in the rotated spatial fields.

For sharper small-coset comparison, put g and h on distinct temporal sheets, separated by a fixed fraction of N. This is an exact Cartan time-slice gauge change: move the h factor of the wrap \(gh\) to the other sheet, leaving all static Abelian spatial links unchanged. One can then spread non-Cartan g over a temporal interval of length proportional to N adjacent to its sheet and disjoint from the h sheet: conjugating spatial links by the g ramp changes them by \(O(\theta/N)\) because every spatial link is \(I+O(1/N)\); the compensating temporal links differ from their g=I counterparts by the same bound. More explicitly one can increase the gauge transformation from identity to g on the side with g at the adjacent endpoint, cancelling that g link, and leave all time slices not in the chosen interval at identity; the only remaining change is the smooth ramp on the original internal temporal edges. Thus on the same AP Hilbert space (with its unitary gauge-transformed full actual root)
\[
 \|D(g,h)-D(1,h)\|\le C\theta/N .
\]
On a fixed Cartan interval \(G\subset H\) near identity, the original static time-coercivity result gives \(\sigma_{\min}(D(1,h))\ge c/N\). Choose \(\theta_0>0\) fixed sufficiently small. The actual full gap is \(\ge c/(2N)\) on the **pointwise** good region \(\theta\le\theta_0, h\in G\). In particular the original canonical terminal inverse \(D_b^{-1}=a_b I+b^{-1}Q_b(D^{-1}-I)Q_b^\dagger\) is bounded there. No perturbation of \(Q_b\) was substituted for the actual long rooted transport.

## Bound the full Cartan angular contrast at fixed coset using two separated sheets

Use a high-power capped Pf determinant \(\widetilde F_\mu(g,h)\), singular replacement \(s\mapsto(s^{2m}+\mu^{2m})^{1/(2m)}\), \(m\ge3\), and \(\mu=K_0\log N/N\) with K0 sufficiently large. In the separated-sheet gauge, let the two parameters move the coset g along a path of bounded length and the Cartan angle h along its circle. Their Wilson kernel first variations A,B are supported on the respective temporal sheets, each has HS norm \(O(N^{3/2})\), and the mixed Wilson derivative is exactly zero because the fine link dependencies are disjoint. The actual Wilson gap remains uniform for every intermediate g,h as above. The doubled overlap mixed derivatives are consequently genuine contour products \(W A W B W+W B W A W\), and the capped log determinant mixed derivative also includes the two first variations separated by root resolvents. Each trace contains a round trip between the separated sheets: the weighted-matrix argument of ADJOINT_OVERLAP_WINDING_UV_ANGULAR_HESSIAN.md gives
\[
 |\partial_g\partial_h\log\widetilde F_\mu(g,h)|
 \le C N^3\mu^{-3}\exp(-c\mu N)
\]
for unit-speed coordinate paths. This loss estimate is deliberately loose in its polynomial factor, sufficient since \(\mu=K_0\log N/N\). Integrating both actual phase variables shows the capped Cartan double ratio differs from the g=I Cartan profile by \(o(1)\), uniformly in all g. At g=I the static temporal alias proof from the magnetic packet applies to this cap as well: the sixth derivative trace costs \(O(N^3\mu^{-2})\) (integrated low count is \(O(N^3s^4)\)); alias multiplies by \(N^{-5}\), giving \(O((N\mu)^{-2})\). Therefore, with \(L(g)=\widetilde F_\mu(g,h_*)\) on one fixed Cartan reference phase,
\[
 c L(g)\le\widetilde F_\mu(g,h)\le C L(g)
 \qquad\text{uniformly in both true angular parameters.}
\]
The g-dependent scalar \(L(g)\) has **not** been shown to be constant or to have a small log contrast on the sphere.

## Canonical conditional small-coset result and precise missing supplier

The existing rank perturbation estimate gives \(T_b(g,h)\le C_{M_t}\widetilde F_\mu(g,h)\le C L(g)\) at all phases, including unsaturated actual zeros; \(t/\mu=O(M_t/\log N)\), and no angular rank/source effect is dropped. On \(\theta\le\theta_0,h\in G\), actual fine gap \(c/(2N)\), the physical 4D count, and \(2m>4\) give
\[
 |\operatorname{Pf}(CD(g,h))|\ge
 e^{-C(1+(N\mu)^4)}\,\widetilde F_\mu(g,h).
\]
For example sum \(\log(1+(\mu/s)^{2m})\) against the fine counting measure: below μ integrate the logarithmic derivative against \(C(1+Ns)^4\) starting at \(c/(2N)\), above μ sum convergent dyadic shells. Thus for each fixed coset in this cap, and under any mixture of such cosets with the exact Wilson coset density truncated/conditioned to this cap,
\[
 \frac{\int_G\operatorname{Pf}(CD(g,h))dH(h)}
 {\int_H T_b(g,h)dH(h)}
 \ge \exp[-C(1+(\log N)^4)].
\]
Use the physical nonnegative Pf orientation on the admitted zero-center fields; otherwise this is an absolute comparison. The corresponding genuine canonical angular law sees the actual retained spectral good event with this lower, via \(T_b\ge a_b^{r/2}|\operatorname{Pf}D|\). It retains all Gaussian minor sources and contacts and has no full-coset uniform claim.

To extend to the **untruncated** actual rank-one conditional coset law it is sufficient, in addition to the comparison above, to show that the unknown pressure L(g) does not overwhelm the Wilson polar concentration. An explicit checkable sufficient criterion is
\[
 \sup_{\theta>\theta_0}\log L(g)-\inf_{\theta\le\theta_0/2}\log L(g)
 \le \tfrac12\kappa\big[\cos(\theta_0/2)-\cos\theta_0\big].
\]
Then coset integration, using the exact Wilson exponent and comparing the outer cap upper to the inner cap lower (which also costs \(C\log^4N\) from the genuine low Pf), gives exponentially small tail in the true top law if \(\kappa\gg\log^4N\). The fixed positive solid angle of the inner cap suffices. This is not implied by pure Wilson polar concentration alone. To obtain a **uniform** rather than stretched-log canonical lower even within the small cap also needs a physical-scale cutoff μ≈1/N Cartan contrast or a sharper actual retained low-window supplier; the winding bound at μ≈1/N does not give it. This proof gives a genuine two-seam conditional estimate, but neither missing coset pressure nor physical-scale IR improvement is proved. No ambient or score claim.
