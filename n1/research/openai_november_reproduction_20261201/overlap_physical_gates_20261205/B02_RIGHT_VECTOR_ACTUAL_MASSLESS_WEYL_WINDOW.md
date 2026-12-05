# B02: right-vector comparison improves the actual massless Weyl window

Use the original admitted adjoint AP overlap and original positive normalized massless gauge law \(\nu=p_0\,d\mu_g/Z\) at \(\beta=4\log N\). This extends the already proved moderate Weyl estimate closer to zero. It does not control the deeply soft rooted inverse pressure or close B02.

Let \(S=D^\dagger D\). Use the positive cubic Fejér endpoint filter \(F_M(s)=P_M(1-2s)^3\), \(P_M(\cos\theta)=[\sin(M\theta/2)/(M\sin(\theta/2))]^2\). For small \(\eta\) take \(M\ge2\) as specified below; at fixed larger \(\eta\) the bound follows from the finite number of modes per site. The filter has degree \(3(M-1)\), norm at most one, is bounded below by a constant when \(\sqrt{s}\le\eta\) for \(M=\lfloor(4\eta)^{-1}\rfloor\), and its free AP normalized trace is \(O(M^{-4})\). The previous quantitative proof estimated a random operator norm over the whole comparison box. The trace only requires comparison on a fixed local basis column. Every random-minus-free difference can be ordered with a deterministic free vector on its right and a uniformly bounded actual factor on its left.

## True random-to-free Wilson comparison on fixed right vectors

For a root site \(x\) use a contractible comparison box with radius \(R=C M(\ell+1)\) and bind its coordinate-tree gauge to the root. Keep actual links inside, patch the exterior to a free field, and move the AP seam out of the contractible lift by its scalar sign if needed. This is only a comparison for a finite-hop diagonal polynomial entry; no patched-field Pf weight is used. Any needed tree-straightened link is a telescoped product of \(O(R^2)\) actual plaquettes (possibly conjugated by path transports). For each such link \(e\), the true mean bound, using Minkowski on its particular surface rather than a maximum over all plaquettes, is
\[
 \big(\mathbb E_\nu\|U_e^{\rm tree}-1\|^2\big)^{1/2}
 \le C R^2\sqrt{\log(2+\beta)/\beta}.
\]
The adjoint image costs a constant. As the Wilson donor has eight nearest-neighbor hopping directions, for every deterministic vector \(f\) supported in the needed interior there is the genuinely vector-level bound
\[
 \|(\widetilde H-H_{\rm f})f\|_{L^2(\nu;\ell^2)}
 \le C R^2\sqrt{\log(2+\beta)/\beta}\,\|f\|_{\ell^2}.                 \tag{1}
\]
Indeed apply the square-of-sum bound at each output site using the fixed finite degree, take the expectation of each individual link term \(\|\Delta U_e f(y)\|^2\), and sum over sites. AP signs and fixed spin factors are unitary/bounded. No independence or supremum over random links appears. This statement is not applied to a possibly correlated actual right vector.

Let \(D_\ell\) be the bounded finite-hop common binomial sign approximation to \(D\): with a uniform norm bound \(H_{\max}\) on all actual/free/patch donors, \(X_H=1-H^2/H_{\max}^2\) is a positive contraction and the sign polynomial is \((H/H_{\max})\sum_{j=0}^{\ell}c_j X_H^j\), \(c_j=\binom{2j}{j}/4^j\). Its magnitude on the full interval is at most one, including at zero (no gap needed for the patch). On actual admissible and free donors its operator error is \(Cq^\ell\). Write \(\widetilde D_\ell\) for the patch and \(D_{\ell,{\rm f}}\) for free. In the telescoping
\[
 X_{\widetilde H}^j-X_{H_{\rm f}}^j
 =\sum_{a=0}^{j-1}X_{\widetilde H}^{a}
      (X_{\widetilde H}-X_{H_{\rm f}})X_{H_{\rm f}}^{j-1-a},
\]
the right factor is free and deterministic. Expand the squared-donor difference as
\(\widetilde H(\widetilde H-H_{\rm f})+(\widetilde H-H_{\rm f})H_{\rm f}\).
Thus (1) applies in every summand, including the leading donor difference from the extra \(H\) in the odd polynomial. The spin \(\Gamma\) is fixed and can be moved onto the right input in the adjoint case. Summing with \(\sum_{j\le\ell}c_j(j+1)\le C(\ell+1)^{3/2}\) shows for all needed deterministic, finitely propagated vectors
\[
 \|(\widetilde D_\ell-D_{\ell,{\rm f}})f\|_{L^2}
 +\|(\widetilde D_\ell^\dagger-D_{\ell,{\rm f}}^\dagger)f\|_{L^2}
 \le C(\ell+1)^{3/2}R^2\sqrt{\log(2+\beta)/\beta}\,\|f\|.
\]
The analogous statement for \(\widetilde S_\ell-S_{\ell,{\rm f}}\) follows by putting \(D_{\ell,{\rm f}}f\) on the right in one summand and a bounded actual \(\widetilde D_\ell^\dagger\) on the left in the other. Local free propagation is only needed for the right inputs and the finite-hop boundary of the diagonal entry; bounded left factors use their full patched norms.

## Ordered outer Chebyshev comparison

For contractions \(Y=1-2\widetilde S_\ell\), \(Y_{\rm f}=1-2S_{\ell,{\rm f}}\), the exact ordered recurrence is
\[
 T_n(Y)-T_n(Y_{\rm f})=U_{n-1}(Y)(Y-Y_{\rm f})
 +2\sum_{j=1}^{n-1}U_{n-1-j}(Y)(Y-Y_{\rm f})T_j(Y_{\rm f}).
\]
On a fixed root column, the right factor in each term is either the initial deterministic column or a propagated deterministic free vector of norm at most one; the left bounds are \(n-j\). The positive normalized coefficients in \(P_M\) and telescoping its cube with free factors on the right give a total \(CM^2\) multiplier. Compare the exact actual/free donors to their polynomial approximants at additional \(C M^2 q^\ell\), using the proven operator-norm Fejér Lipschitz bound. Trace over the fixed internal components per site, with the original \(\nu\) in the gauge average. The resulting bound is
\[
 \left|V^{-1}\mathbb E_\nu\operatorname{Tr}F_M(S)
             -V^{-1}\operatorname{Tr}F_M(S_{\rm f})\right|
 \le C\left[M^2q^\ell+
 M^4(\ell+1)^{7/2}\sqrt{\log(2+\beta)/\beta}\right].                    \tag{2}
\]
Padding the tree box by the indicated fixed constant in \(R=C M(\ell+1)\) includes every needed free vector and donor hop. The comparison is in the original massless measure, not in an auxiliary warmed gauge law.

## Actual improvement and limit of the result

Take \(\ell=C_0\log\beta\) and fixed \(a<1/16\). For every \(\eta\ge\beta^{-a}\), divide the second term of (2) by \(\eta^4\): the bound is \(C\eta^{-8}\beta^{-1/2}\) times a log power, hence bounded (and tending to zero at the lower edge). Since the first term is also \(O(\eta^4)\), the actual mean count satisfies
\[
 V^{-1}\mathbb E_\nu\#\{\sigma_j(D)\le\eta\}\le C_a\eta^4
 \qquad(\eta\ge\beta^{-a}),
\]
with no endpoint extrapolation. Relative to the prior \(a<1/20\), this reaches genuinely deeper into the spectrum at the original trajectory. The cutoff-resolved inverse-soft bound remains \(O(\epsilon^2)\) above that threshold (dyadic argument), now with e.g. \(\eta_*=\beta^{-1/17}\). For the literal deep rooted contrast of bounded diffuse two-row sources, the previously derived factor \(\sqrt{|S_u|\eta_*^4}\) is accordingly smaller. No assumption on typical spectral values below \(\eta_*\), no full reflected-source bound, and no score change.
At the endpoint the same proof allows the explicit scale \(\eta_*=\beta^{-1/16}\sqrt{\log(2+\beta)}\), for all sufficiently large \(\beta\) and a fixed large enough \(C_0\) in \(\ell=C_0\log\beta\). Indeed the log factor in (2) is \(O((\log(2+\beta))^4)\), which is canceled by the eighth power of the displayed endpoint factor after comparison with \(\eta^4\). The older pure-power choices remain simpler for small-cutoff finite constants. Fixed-order algebra replay passed 13,728 noncommuting donor, right-oriented Chebyshev and cubed-filter identities; pressure and vector estimates are analytic.
