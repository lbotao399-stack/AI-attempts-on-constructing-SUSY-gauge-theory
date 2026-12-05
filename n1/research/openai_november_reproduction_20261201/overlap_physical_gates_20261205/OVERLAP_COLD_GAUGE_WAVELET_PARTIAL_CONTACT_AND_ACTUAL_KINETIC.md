# Literal odd source, actual cold overlap kinetic control and a partial rank-eight wavelet contact
2026-12-05; original adjoint overlap with Wilson parameter m0=1 and half-circle normalization. Same β, same field and original terminal row. Intermediate row enters only the proof diagnostic.

## 1. Actual overlap low modes have small covariant kinetic energy on cold donors

Write \(T_\mu\) for actual unitary covariant shifts (including AP sign), \(\partial_\mu=T_\mu-I\), \(W_\mu=\partial_\mu^\ast\partial_\mu/2\), \(W=\sum_\mu W_\mu\), and \(K=\sum_\mu\gamma_\mu(T_\mu-T_\mu^\ast)/2\) skew. Wilson donor \(A=W-I+K\), \(D=(I+A|A|^{-1})/2\). Suppose globally on a donor that all adjoint plaquette chords are at most small κ (or take any specified cold completion satisfying this). For any two distinct axes all commutators of their forward/backward shifts have operator norm at most Cκ, by the actual plaquette holonomy and multiplication by unitaries. It follows exactly by expanding K² and \(A^\ast A\) that
\[
 A^\ast A=I+\sum_{\mu<\nu}\{W_\mu,W_\nu\}+O_{\mathrm{op}}(\kappa).
\]
For clarity, the diagonal spin part \(-K^2\) is \(\sum_\mu(2W_\mu-W_\mu^2)+O(\kappa)\), and \([W,K]=O(\kappa)\), so all diagonal Wilson terms cancel as displayed. Moreover \(W_\mu W_\nu=\tfrac12\partial_\mu^\ast W_\nu\partial_\mu+O(\kappa)\) by commuting one shift difference through \(W_\nu\), and the first term is positive. Thus \(A^\ast A\ge I-C\kappa\) without a \(\sqrt\kappa\) loss from commuting square roots. In particular \(|A|\ge I-C'\kappa\).

For \(\varphi=|A|^{-1}\psi\), \(2D\psi=(A+|A|)\varphi\). Take the real part after pairing with \(\varphi\), using skew K:
\[
  \tfrac12\sum_\mu\|\partial_\mu\varphi\|^2
   =\langle\varphi,W\varphi\rangle
   \le C\|\psi\|\|D\psi\|+C\kappa\|\psi\|^2 .
\]
Also \([\partial_\mu,A^\ast A]=O(\kappa)\) by shift expansion. The positive square-root resolvent integral yields \([\partial_\mu,|A|]=O(\kappa)\) (uniform since \(A^\ast A\ge \tfrac12 I\)). Commuting a single difference through \(\psi=|A|\varphi\) gives
\[
 \sum_\mu \|\partial_\mu\psi\|^2
   \le C \|\psi\|\|D\psi\|+C\kappa\|\psi\|^2.
\]
A spectral \(|D|\le\ell\) subspace on a globally cold donor consequently has kinetic norm \(O(\sqrt{\ell+\kappa})\), using the **overlap** low spectrum, not the Wilson donor count. Bound need not be sharp in ℓ.

## 2. Many cold boxes on the true ambient field, with its raw exterior unchanged

Assume uniform admissible Wilson kernel gap for the true D and the used comparison donors. Take B-scale cold windows with bounded overlap, each with an interior union of whole d-blocks, with d a power of 3, and \(d\ll \sqrt B\). Use scalar partitions \(\chi_i\) equal to one on these interiors and their nearest neighbors, supported inside an agreement buffer of thickness \(c B\), with lattice Lipschitz \(C/B\). Require for each good window a genuine donor matching its actual links through the buffer (common gauge coordinates there) and globally satisfying the chord cap κ. This is an explicit hypothesis, not a claim that a given top-law exterior admits it. E.g. a chart completion by tapered small axial links is possible when there is a suitable box chart and \(B^2\kappa\ll1\); if used it needs the already proved donor construction and a fixed numerical adjustment to κ.

Actual overlap locality with the real Wilson kernel gap gives
\[
 \|(D_{i,\rm donor}-D)\chi_i\|_{\rm op}\le C e^{-c' B}.
\]
The needed square sum is not multiplied by the number of windows. Indeed the vector-valued overlap commutator satisfies \(\sum_i\|[D,\chi_i]\psi\|^2\le C B^{-2}\|\psi\|^2\): for its kernel at (x,y), at most a fixed number of windows is nonzero at either endpoint and the square sum of \(|\chi_i(x)-\chi_i(y)|\) is bounded by \(C\min\{1,d(x,y)^2/B^2\}\). Use the exponential first-moment Schur bound with target fibers \(\ell^2_i\). The donor difference term is square-summed against \(\|\chi_i\psi\|\), whose sum of squares is bounded by overlap. For any \(\psi\) in the true original fine \(|D|\le\ell\) spectral space,
\[
 \sum_i\|D_{i,\rm donor}(\chi_i\psi)\|^2
 \le C(\ell+B^{-1}+e^{-c'B})^2\|\psi\|^2.
\]
Apply Section 1 to \(\chi_i\psi\) and sum by Cauchy–Schwarz. On the union G of interior d-blocks this yields
\[
 \|\nabla_U\psi\|^2_{G}\le C(\ell+B^{-1}+\kappa)\|\psi\|^2.
\]
No commutation of a low spectral projector with a physical cutoff is assumed: the commutator used is the local D itself, with bounded sum of cutoff gradients before the spectrum is measured.

Native hierarchical averaging on each such d-block has covariant Poincaré bound \(\|(I-P_d)\psi\|_C\le C[d\|\nabla_U\psi\|_C+d^2\kappa_C\|\psi\|_C]\), by actual paths and plaquette reorderings. Block projections commute with the union indicator. Thus
\[
 \|\mathbf1_G(I-P_d)\Pi_\ell\|_{\rm op}\le
 \Theta_d(\ell):=C[d(\ell+B^{-1}+\kappa)^{1/2}+d^2\kappa].
\]
This gives for the literal fixed gauge-covariant curvature row w (no move of sharp times or spin contractions)
\[
 \|\Pi_\ell(I-P_d)w\|\le \Theta_d(\ell)\|\mathbf1_G w\|+\|\mathbf1_{G^c}w\|.
\]
The hot term is source-weighted, not a hot-cell counting fraction. This estimate is useful even when the literal curvature row itself has no derivative control. If a smoother physical row is available the same cell inequality with \(\nabla_U w\) gives an independent upper, and one can take the smaller result. For d growing slowly with B, \(d=o(\sqrt B)\), \(d^2\kappa=o(1)\), and \(\ell\lesssim a=1/N\), the cold contribution is o(\(\|w\|\)). A generic ambient proof must still control the true source hot weight and live pole distribution jointly, not merely the average curvature.

## 3. Cheap partial rank-eight contact plus genuinely unresolved wavelet remainder

Let \(P=P_b\) be the original fixed terminal projection. Use the true nested same-history \(P_d\), d|b, so \(P\le P_d\). For the two literal rows set \(u_d=P_d u,\ v_d=P_d v\), \(r_u=(1-P_d)u,\ r_v=(1-P_d)v\). Form P⁺ by adjoining **only** the two vectors \((P_d-P)u,(P_d-P)v\) and Γ,J orbits to P, giving rank growth ≤8. Thus \(P_d u,P_d v\) belong to P⁺ and P is unmodified. Define stripped diagnostic augmented top \(S^+\) with this P⁺; its contact budget can be smaller than full fine-source augmentation and requires a separate proof. We do not claim a comparison of ratios between nonnested diagnostic source spans.

The exact original divided row is the genuine finite expression
\[
 u^\ast Gv=u_d^\ast Gv_d+r_u^\ast Gv+u_d^\ast G r_v.
\]
Apply the positive augmented contact estimate only to the first term's difference from \((Pu)^\ast G(Pv)\); the low and high parts of the last two terms retain the literal original same-mass G. On the top detector event \(f=S_P/p\gtrsim\varepsilon^{-2}\) the expected original raw/top is at most
\[
 C\varepsilon(1+\sqrt{\mathbb E_{\nu_P}[S^+/S_P-1]})
 + C\varepsilon^2+\sqrt{I_{r_u} I_v}+\sqrt{I_{u_d} I_{r_v}},
\]
with the genuine original-top low spectral integrals \(I_w\) of the earlier cold moment theorem at \(\lambda\asymp a\), and physical row norms product O(a). Quantities are not altered on the unmeasured detector complement; true nonzero-index strata stay in the separate through-zero theorem.

In particular combine Section 2 with source-resolved co-mobility (γ>1/2) for the remainder vectors and other low response vectors, or its weighted exceptional integral. On that good event their \(M\)-envelope for r gains the exact factor \((\Theta_d(\lambda)+\|\mathbf1_{G^c}w\|/\sqrt a)^2\), if the physical row norm is \(O(\sqrt a)\). More generally keep the square on this factor inside the original top expectation together with \(f^{-1}\) and the exceptional event. This is a quantitative cold-law test, not an inference of signed low mass from bulk pressure. In particular \(\Theta_d\to0\) alone cannot dispose of an arbitrarily deeper undetected pole, and \(\beta\)-thermal good-box frequency alone does not supply the hot-row bound. These are the separate remaining analytic targets.
