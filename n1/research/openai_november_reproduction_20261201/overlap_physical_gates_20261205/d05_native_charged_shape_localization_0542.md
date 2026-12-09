# The native charged-sector localization test for the D05 shape

Pinned assessment input: main `ce301a0aa5a4d3428e4f948e7f7bd04e8845f23d`, original massless thermal overlap source and gauge law. Uses the established [two-region source law](../../overlap_adjoint_20261205/chiral_bilinear_separation_law.md), (1)–(2), without altering the source, contact subtraction, running coupling, or charged sector. This criterion concerns the separated shape; it earns no new rubric credit.

## Pointwise comparison with the scalar kernel projector

On an admitted field in the pure selected-Weyl quartet sector, set \(H_x=E^*\mathbf1_xE\) on the actual kernel. These matrices are positive quaternionic Hermitian \(2\times 2\) and \(\sum_x H_x=I\). Let \(\tau=\operatorname{Tr}_{\mathbb C}/2\), \(p_x=\tau H_x/2\), and \(R_x=H_x-p_x I\). The \(p_x\) are nonnegative, sum to one, and are proportional to the local trace of the zero-mode projector. Equip the traceless quaternionic Hermitians with real norm \(\|R\|^2=\tau(R^2)/2\) and its complexified Hermitian norm for Fourier transforms. The eigenvalues of \(R_x\) are \(\pm\|R_x\|\), so \(\|R_x\|\le p_x\) and \(\sum_x R_x=0\).

At each field the ordered pair law from the native source is
\[
q_U(x,y)=\tfrac12[(\tau H_x)(\tau H_y)-\tau(H_xH_y)]
=p_xp_y-\tfrac12\tau(R_xR_y).
\]
This is exactly the source coefficient divided by its homogeneous coefficient at the field, not a Wick or vacuum-probability substitution. For physical momenta \(k\), write \(z_x=e^{ik\cdot x/N}\), \(\bar z_p=\sum_xp_xz_x\). Then
\[
\widehat q_U(k)=|\bar z_p|^2-\left\|\sum_x z_x R_x\right\|^2.
\]
For each \(p_x>0\) put \(v_x=R_x/p_x\). Since \(\sum p_xv_x=0\), Cauchy–Schwarz gives
\[
\left\|\sum_x z_xR_x\right\|^2
=\left\|\sum_x p_x(z_x-\bar z_p)v_x\right\|^2
\le (1-|\bar z_p|^2)\sum_x p_x\|v_x\|^2
\le 1-|\bar z_p|^2.
\]
Terms with \(p_x=0\) vanish. In particular, pathwise,
\[
1-|\bar z_p|^2\ \le\ 1-\widehat q_U(k)\ \le\ 2(1-|\bar z_p|^2).
\]
The constants are optimal for abstract positive resolutions: \(H_a=H_b=I/2\) gives the lower one, whereas complementary rank-one projections at \(a,b\) give the upper one (choose unequal phases).

## Exact continuum-shape obstruction

Average with the original normalized \(p_{\rm red}d\mu_\beta\) law on the quartet sector, not the massless vacuum gauge probability. With \(\sigma_N\) the actual homogeneous-source-normalized displacement law, and \(\rho_N\) the displacement law of two independent draws from \(p\) on the same field under this same law, take \(d(u)=\sum_{i=1}^4(1-\cos 2\pi u_i)\). The exact inequality is
\[
\int d\,d\rho_N\ \le\ \int d\,d\sigma_N\ \le\ 2\int d\,d\rho_N.
\]
The function \(d\) is continuous on the unit torus and vanishes exactly at coincidence. Thus along any subsequence \(\sigma_N\) tends to the diagonal displacement atom if and only if the scalar projector mass collapses in the following precise sense: for each fixed physical \(r>0\), the averaged within-field probability that two independent draws from \(p\) are farther apart than \(r\) tends to zero. This follows from continuity of the compact-torus test and the positive lower bound for \(d\) off the \(r\)-ball. Conversely, a positive lower bound on that scalar displacement at a fixed physical scale (or directly on its chordal mean) forces genuinely separated mass in every corresponding subsequential limit of the original source law. For example, \(0\le d\le8\), so if \(\int d\,d\rho_N\ge\varepsilon\), then \(\sigma_N(d>\varepsilon/2)\ge\varepsilon/16\). Joint compactness gives a subsequential limit with a positive fixed separated test; translation invariance is preserved. This does not by itself give the same pair of nonnegative profiles a liminf along the whole family.

The reduction distinguishes localization of the actual rank-four kernel from polarization or Wick signs: the latter cannot hide an averaged scalar physical spread. It suggests estimating the scalar projector concentration function under the charged reduced-Pfaffian law, not under an ordinary vacuum sample. The input smooth seed alone does not control that law. Even a full spread bound would still need an independently fixed composite normalization with nonvanishing homogeneous physical coefficient and a common continuum hierarchy before D05 is complete.

Check: independently enumerated 27,225 exact diagonal two-color quaternionic resolutions with four phases \(1,i,-1,-i\) and integer weights of denominator eight; compared direct ordered pair Fourier sum to the formula, checked both inequalities, and found both constants attained. This is an algebra check, not gauge sampling.
