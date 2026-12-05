# Sharpness of the actual positive-micro-mass top transport under conditioning

The unchanged canonical adjoint AP overlap, original terminal and original gauge action admit genuine positive-Haar, index-zero gauge conditionings for which the actual moving top laws separate at log-mass steps \(\delta\gg\beta/V\). This complements the previously proved ambient upper for \(\delta=o(\log N/V)\) (here \(\beta=4\log N\)). The construction is a fixed, nonlocal conditioning of the **original** gauge law, not a competing model; it gives no lower for the ambient top or the literal moving absolute law.

Write \(D_m=(1-m)D+mI\), \(p_m=\operatorname{Pf}(C_{\rm Maj}D_m)\), \(T_m=\operatorname{Pf}(C_{\rm Maj}(D_m+\tau Q^\dagger Q))\). All fields are actual, AP and untwisted. Keep the actual \(Q(U),\tau\) fixed as functions of the gauge history while varying mass. Its physical-terminal rank \(r\) is bounded independently of \(N\). Use the genuine compatible adjoint orientation \(p_m,T_m>0\) when \(m>0\); the fixed canonical scalar contact factor does not affect the mass scores. The earlier exact rank inequality gives
\[
 \big|m\partial_m\log T_m-m\partial_m\log p_m\big|\le r/2 .
\]
For the original \(S=D^\dagger D\), the exact bare normalized log-mass score is
\[
 d_m(U)=\frac12\sum_j
    \frac{m^2(1-\sigma_j^2)}
         {m^2+(1-m^2)\sigma_j^2}.
\]
Fix a compact positive micro-mass range \(m\in[c_-N^{-2},c_+N^{-2}]\).

## Two actual AP gauge charts with opposite score scales

* **High score.** Use the full-width index-neutral protected flux-slab center of the actual AP overlap. The strict canonical collar, index zero and \(E_W\le CV/\beta\) hold on the cofinal tiled sequence of that construction. The localized native overlap singular reservoir has \(j\ge c V/\beta\) slots with \(\sigma\le N^{-M}\) for any fixed \(M>2\), by actual donor exponential locality and guard-truncated index bands on the slab. Select one sufficiently small open true product-Haar chart \(E_1\) around that center so these singular values stay at most \(2N^{-M}\) by operator-norm continuity (and \(\sigma\)-Weyl Lipschitz), the original collar stays strict, the index remains zero, and \(E_W\le CV/\beta\) still holds. One can choose a uniformly described fine cap of radius \(c N^{-M-1}\) in tree frame. Its Haar volume can be extremely small; only positivity is needed. The same slightly reduced \(c\) works at both endpoints and every intervening \(m\): on \(E_1\), \(m\partial_m\log T_m\ge c V/\beta-r/2\).
* **Low score.** Use a true near-free AP chart \(E_0\) with all links within \(c/N\) in a tree frame of the trivial holonomy, where \(c\) is small and independent of \(N\). Both charts can be disjoint by fixing a protected plaquette whose central curvature is order \(\beta^{-1/2}\) in \(E_1\) and at most \(O(N^{-1})\) in \(E_0\). Strict admitted support and zero index hold on \(E_0\). The AP free singular spectrum has gap \(\ge c_0/N\), and its true four-dimensional discrete count gives \(\sum_j\sigma_{j,\rm free}^{-2}\le CV\) by dyadic summation (on each bin \(u\to2u\), contribution \(\le CVu^2\)). The actual donor gap makes \(D\) operator-Lipschitz in the maximal link displacement on this cap. For small enough cap, \(\sigma_j(U)\ge\sigma_{j,\rm free}-c_0/(2N)\ge\tfrac12\sigma_{j,\rm free}\). Hence on \(E_0\), \(d_m(U)\le Cm^2 V\le C\). The actual shifted \(m\partial_m\log T_m\) is consequently at most \(C+r/2\). This is an algebraic estimate in the true massive terminal, without replacing its measure by a free measure.

Thus there are actual charts at thermal-energy scale, both admissible, real and index zero, on which growth rates differ by
\[
 G_N=c V/\beta-C-r .
\]
At each cutoff both have strictly positive original positive-top measure at every positive mass. The thinner thermal-volume slab of the prior construction gives the same argument with \(cV/\beta^2\), if one wants the high chart before thinning to retain the usual exponential-volume pressure scale. No such pressure-scale assertion is needed for the full-width construction here.

## Exact mass transport on a fixed conditioned true law

Take \(a,b\) in the given micro-mass range with \(b>a\), let \(\delta=\log(b/a)>0\), \(L_N=G_N\delta\), and suppose \(G_N>0\). Select measurable positive-Haar subsets \(E'_0\subset E_0\), \(E'_1\subset E_1\) whose restricted **actual** top masses at \(a\) have odds \(Z_a(E'_1)/Z_a(E'_0)=e^{-L_N/2}\). This is always possible by nonatomicity of the original compact Haar law and positivity of its actual density; keep one chart and cut the other mass to the required value. The chosen event \(E=E'_0\cup E'_1\) is held exactly fixed for all later mass comparisons; no derivative of the event is taken.

Integrating the pointwise score separation in \(\log m\) gives
\[
 \frac{ Z_b(E'_1)}{Z_b(E'_0)}
 \ge e^{L_N}\frac{Z_a(E'_1)}{Z_a(E'_0)}
 =e^{L_N/2}.
\]
Therefore, for the normalized actual top law restricted to \(E\) at each mass,
\[
 d_{\rm TV}(\nu^E_a,\nu^E_b)\ \ge\ 
 \nu^E_b(E'_1)-\nu^E_a(E'_1)
 \ \ge\ \tanh(L_N/4).
\]
The TV convention is the supremum over events. In particular a comparable positive micro-mass step gives TV approaching 1 in this family of true conditioned laws; even \(\delta\gg \beta/V\) suffices. At \(\delta\asymp\beta/V\) the lower can stay strictly positive. The rate uses a cofinal subsequence and fixed physical terminal resolution, not all lattice sizes or new score evidence.

## What is needed for the original absolute-mark law

Use the actual literal \(J_m=n_m/T_m\), including all ordered sources and contacts. On this same fixed conditioning and for those sectors where the means are positive, the two phase-space odds in the literal absolute law satisfy exactly
\[
 \frac{ \nu^{E,|n|}_b(E'_1)/\nu^{E,|n|}_b(E'_0)}
      { \nu^{E,|n|}_a(E'_1)/\nu^{E,|n|}_a(E'_0)}
 =
 \frac{ Z_b(E'_1)/Z_b(E'_0)}{Z_a(E'_1)/Z_a(E'_0)}
 \cdot
 \frac{\nu_b(|J_b|\mid E'_1)\,\nu_a(|J_a|\mid E'_0)}
      {\nu_b(|J_b|\mid E'_0)\,\nu_a(|J_a|\mid E'_1)}.
\]
If this actual normalized anchor ratio for the mark is bounded below by \(e^{-o(L_N)}\), the same exponential odds growth transfers; without that bound literal nodes or strong conditional mark decay may remove it. Initial calibration of *top* odds is also not calibration of absolute-*mark* odds. The actual source is not presumed nonvanishing on the high chart or replaced by a positive auxiliary insertion. This example rules out unconditional transfers uniform over all admissible original-law conditionings, but not an ambient or source-local proof that controls the relevant marked pressures. No full gate or score claim.
