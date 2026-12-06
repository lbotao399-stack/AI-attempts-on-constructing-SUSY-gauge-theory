# Center-neutral odd curvature frame on the literal positive-time overlap algebra
Dec 6, 2026 02:42 UTC. Gauge-invariant readout and exact saturated comparison, not an ambient sign claim.

Pick a positive-time vertex x whose two spatial clovers lie entirely on the positive side of the chosen AP cut. Let \(F_x,G_x\in\mathbb R^3\) be their actual adjoint curvature colors (e.g. 12 and 13). With the invariant metric and oriented cross product of the adjoint SU(2) image, define
\[
 X=(F,G,F\times G),\quad
 D=(|G|^2F-(F\cdot G)G,\ |F|^2G-(F\cdot G)F,\ F\times G),\qquad
 \Delta=|F\times G|^2 .
\]
Here each entry is a color vector; no gauge frame choice or square-root operation is used. Every local operator \(\Psi_i(x)=X_i(x)^a\lambda^a(x)\) is a fermion-parity odd spinor in the positive-time algebra. It is gauge invariant and center neutral, including under nontrivial one-form winding transformations: X and lambda transform simultaneously in the adjoint, and the contractible spatial clovers are invariant under closed center cochains. A mixed readout may keep any spin smearing supported entirely within positive time. This is not a claim of reflection positivity of its norm.

## Exact polynomial saturation over the actual measure
The color identity, including collinear cases, is
\[
 \sum_i X_iD_i^T=\sum_i D_iX_i^T=\Delta I_3 .
\]
Indeed \(D_1,D_2\) lie in span(F,G), pair with the matching frame vector to give \(\Delta\), and kill the other; \(D_3=X_3\) kills that plane and has self-pairing \(\Delta\). The resulting identity holds polynomially even at degenerate frames. Therefore, for any literal local colored spin row H (including the original curvature–spin contraction without projection),
\[
 \Delta\, (H^a\lambda^a)=\sum_i (H\cdot D_i)\Psi_i .
\]
This is a Grassmann polynomial identity before any integration, applies with arbitrary derivative/spin and global Majorana conventions, and keeps exact contractions. H with several spin components acts componentwise. If the literal color row has been adjoint-parallel transported from another site, apply the identity at the site of the fermion after that transport, which preserves its simultaneous gauge covariance.

For two ordered endpoints x,y, the original raw Pfaffian minor pairing \(n_{xy}\), defined with the full massive AP overlap and actual terminal, obeys
\[
 \Delta_x\Delta_y\,n_{xy}=\sum_{ij}\operatorname{Pf}\text{-pair}\big[(H_x\cdot D_i(x))\Psi_i(x),\,(H_y\cdot D_j(y))\Psi_j(y)\big] .
\]
The bracket denotes the same ordered saturated Grassmann integral giving n; all signs, spin smears, Pfaffian and AP images are unchanged. Variable scalar coefficients stay inside their corresponding gauge integral. For sums over x,y this identity is termwise, not a claim that a single endpoint-independent weight factors through a smeared sum. Where \(\Delta_x\Delta_y>0\), the exact combined readout has the literal pointwise sign; its individual components need not.

For any real analytic native gauge variation, the identity differentiates on the same history with every contact: the left side combines \(\Delta_x\Delta_y n'\) and \((\Delta_x'\Delta_y+\Delta_x\Delta_y')n\); on the right differentiate \(H\cdot D_i\), \(\Psi_i\), and the full Pfaffian kernel, twice if needed. For example \(\Delta'=2(F\times G)\cdot(F'\times G+F\times G')\). At a collinear point \(\Delta=\Delta'=0\), but \(\Delta''\) generally survives. Omitting that term would not be a second-order identity.

## Actual normalization and obstruction
For a fixed literal ordered pair, define \(D=\Delta_x\Delta_y\) and \(\varepsilon>0\). Multiplying all frame coefficients by \((D+\varepsilon)^{-1}\) yields a regularized reader with exactly the original signed normalization and raw integrand \(D n/(D+\varepsilon)\). Its signed error is bounded, without artificial stationary reweighting, by
\[
 |I-I_\varepsilon|
 \le Z_{\rm abs}\,\mathbb E_{\mu_{\rm abs}}\frac{\varepsilon}{D+\varepsilon}
 \le Z_{\rm abs}\big[\mu_{\rm abs}(D\le a)+\varepsilon/a\big]\quad(a>0).
\]
Here \(\mu_{\rm abs}=W|n|/Z_{\rm abs}\) is the absolute law of the very pair being considered. One cannot apply that single-pair bound to a fully summed mark by conditioning on pair indices with the integrated sum's absolute law. For a full sum, either choose a common field multiplier and quantify its own nodal factor, or bound sum of genuine pair absolute errors divided by the original full-sum \(Z_{\rm abs}\).

This identifies a true marked angular alignment requirement. A small \(\mu_{\rm abs}(D\le a)\) (at the requisite rate) is not a consequence of the Wilson energy upper bound; Wilson-small clovers may all be aligned. Quantitative error relative to the signed \(I\) still requires the factor \(Z_{\rm abs}/|I|\). At fixed finite size, where nonparallel F,G occurs on some open set and the clovers are analytic, \(\{D=0\}\) has Haar measure zero globally (provided each endpoint's \(\Delta\) is a nonzero analytic function). Thus \(I_\varepsilon\to I\) by dominated convergence under the exact finite measure, without uniformity. This does not prove that \(I\) has a sign, and does not change the score.

## Finite checks
For \(F=(2,1,0)\), \(G=(1,1,2)\), \(F\times G=(2,-4,1)\), \(\Delta=21\), and the three dual rows are \((9,3,-6),(-1,2,10),(2,-4,1)\). Their outer products with the corresponding X columns sum exactly to \(21I_3\). For \(G=cF\) the duals all vanish, as does \(\Delta\), so the undivided identity remains valid.

Actual admitted lattice fixture for the nontrivial color span: take spatial extents ≥3 and a positive-time vertex x, with only \(U_2(x+\hat1)=\exp(\alpha i)\) and \(U_3(x+\hat1)=\exp(\beta j)\) changed from the identity. Spatial clovers in planes 12 and 13 at x each see one nonidentity face of the matching quaternion axis, so their curvature vectors are nonzero and orthogonal for small nonzero angles. All plaquette deficits stay below the stipulated cap by choosing the angles sufficiently small; the AP twist is untouched. This fixture witnesses \(\Delta_x>0\) for the actual geometry, not nonzero Grassmann expectation or ambient prevalence. Single-site witnesses at either endpoint prove the separate analytic \(\Delta_x,\Delta_y\) are not identically zero; their product is then not identically zero on the connected gauge link manifold.