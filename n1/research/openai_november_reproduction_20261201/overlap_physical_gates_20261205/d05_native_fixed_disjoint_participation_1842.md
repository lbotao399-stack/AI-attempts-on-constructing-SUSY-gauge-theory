# D05: a finite disjoint-profile noncontact certificate

Use the original AP half-overlap, collar and \(\beta=3\log N/\pi^2\). On the true minimal \(+4\) sector let \(E\) embed the two quaternionic kernel lines, \(H_f=E^\dagger fE\), and \(\tau=\operatorname{Tr}_{\mathbb C}/2\). Keep the actual \(p_{\rm red}\) and independent opposite-Weyl separated calibrator \(c_1\).

The [native positive pair law](../../overlap_adjoint_20261205/chiral_bilinear_separation_law.md) is
\[
 P_U(f,g)=\tfrac12[(\tau H_f)(\tau H_g)-\tau(H_fH_g)] .
\]
For \(f,g\ge0\) it is nonnegative; \(P_U(1,1)=1\). Its pure-charge separated raw coefficient is \(2p_{\rm red}P_U(f,g)\), and the matched Gaussian same-chirality comparator vanishes on disjoint supports. At \(f=g\), the algebraic expression is \(\det_{\mathbb H}H_f\), the product of the two quaternionic eigenvalues. No repeated physical contact observable is substituted for this diagonal algebra.

## Fixed cell cores with explicit gap losses

Partition the unit physical torus into cubes of side \(\ell=1/m\), \(m\ge2\) fixed. Pick smooth core profiles \(f_{si}\) totally inside distinct cells of a translated partition \(s\), with a fixed positive support gap, \(F_s=\sum_i f_{si}\le1\), and each core equal to one away from its boundary layer. Put \(r_{si}=\tau H_{f_{si}}/2\) and \(e_s=1-\sum_i r_{si}\). Bilinearity and the quaternionic determinant give
\[
 \sum_{i\ne j}P_U(f_{si},f_{sj})
 =\det_{\mathbb H} H_{F_s}-\sum_i\det_{\mathbb H}H_{f_{si}}
 \ge [1-2e_s-\sum_i r_{si}^2]_+ .
\]
Indeed the eigenvalues of \(H_{F_s}\) lie in \([0,1]\), so their product is at least their sum minus one. The arithmetic–geometric mean bounds each subtracted determinant by \(r_{si}^2\). Positivity of every separated cross term permits clipping **before** the gauge integral. The inequality is fieldwise and needs no chosen frame for the two kernel lines. Integer cross-products checked it for all 8,281 diagonal two-cell effects with entries on the twelfth grid and sum at most the identity; the determinant argument gives the noncommuting general case.

A finite family of cyclic shifts by \(k\ell/J\) in all four coordinates, \(0\le k<J\), has mean \(e_s\le\varepsilon=C(w/\ell+1/J)\), where \(w\) is the physical boundary layer width. At each physical point, count the equally spaced phases within the given layer in each coordinate and use a union bound; then integrate against the actual one-site kernel probability, which is normalized. This estimate is uniform field by field and in \(N\).

Define \(B_U=J^{-1}\sum_s[1-2e_s-\sum_i r_{si}^2]_+\). For a simple sufficient event one can use \(\frac1J\sum_s\max_i r_{si}\le1-2\varepsilon-\theta\): then \(\sum_i r_{si}^2\le\max_i r_{si}\), so \(B_U\ge\theta\). More generally Jensen allows the mean quadratic participation directly.

A strictly positive lower bound on \(\int_{\mathrm{minimal},+4}p_{\rm red}B_U\,d\mu_\beta/c_1\) suffices for a positive calibrated sum of a finite fixed list of separated tests. It does not assume that total charged weight divided by \(c_1\) is bounded. In particular arbitrarily large contact-localized weight cannot contribute negative terms to the criterion. The finite list yields a positive subsequential lower witness for at least one pair; it does not by itself imply convergence or positive liminf for a preselected pair. The original integrated lower on \(B_U\), and the required common continuum statement, remain open. No gate or score change.
