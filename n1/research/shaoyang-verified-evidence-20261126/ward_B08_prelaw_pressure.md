# B08: positive averaged native predicted plaquette at an explicit bare-coupling threshold

Sources: actual positive first-body [#173, Eqs. (2)–(8)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6f35f9b6f6f9a4b23df8cd97ceab08ab6ab3e5f8/n1/research/cliff40_20261126/16/native_body_face/native_body_face.md) and [October local orbit](ward_B08_local_gauge_orbit.md). This estimate concerns the original, **pre-noise**, first bare \(48\to16\) positive lifted law at fixed StepData. It does not bound the normalized law with a fixed coarse terminal, and it does not move the official score.

## 1. Uniform normalized pressure for the original pre-noise law

Let \(v=N_f^4\), \(N_f=48\), \(N_c=16\), \(\beta=\beta_W=4/g^2\), and \(S_g=\sum_p\mathrm{price}(U_p)\). With every original tag retained before marginalizing, their conditional total mass is one. The marginal fine law is exactly \(e^{-\beta S_g}P_L(U,m)dU/Z(\beta)\), with the original positive oriented lifted Pfaffian. Keep \(m\), the actual centered lift and the gauge/tag construction fixed when varying \(\beta\); in particular the Pfaffian factor is identical at the two pressure points. If \(\operatorname{Re}(D_W+Q^\dagger Q)\ge\kappa I\) and its norm is bounded by \(B\), then \(P_- /P_+\ge(\kappa/B)^{6v}\) for simultaneous lower and upper bounds. The exponent is half of the \(12v\) matrix dimension; the original common charge and Berezin factors cancel in this ratio. The native cap has \(\kappa=1/2592\); \(B=10\) suffices from \(\|D_W\|<9\) and the original normalized centered average \(\|Q\|\le1\).

For \(\beta\ge1\), restrict all \(4v\) fine links to chord at most \(\beta^{-1/2}\) from identity. A plaquette's chord is at most \(4\beta^{-1/2}\) by bi-invariance, so \(S_g\le48v/\beta\). Under probability Haar, an SU(2) chord ball of radius \(r\le1\) has mass at least \(r^3/16\): its angular cap contains \(0\le\theta\le r\), has radial density \((2/\pi)\sin^2\theta\), and \(\sin\theta\ge2\theta/\pi\) there. Thus with \(C=48+6\log(B/\kappa)+4\log16\),
\[
 Z(\beta)\ge P_+\exp[-v(C+6\log\beta)],\qquad Z(\beta/2)\le P_+ .
\]
Convexity of \(\log Z\) gives its slope at \(\beta\) at least the backward chord slope. Differentiate at the same actual Pfaffian weight and divide by \(v\):
\[
 \frac{E_{\rm pre}S_g}{v}\le \frac{2(C+6\log\beta)}{\beta}.
\]
No global good-field event is needed at the output. This bound is uniform in \(v\) when the same lifted gap and norm bounds are available; it does not independently extend the native N48 gap to all sizes.

## 2. Local curvature transfers to the actual predicted plaquette

Fix one coarse plane-(0,1) plaquette and lift its four native patch/transport windows periodically. Fill each of the finitely many centered trial frame loops, reanchored axial fallback comparisons, displaced central bond comparisons, and the central coarse square by elementary path swaps. Let \(D\ge1\) bound the number of fine face factors in each such filling (including multiplicities); let \(S_p\) be the union of their fine face positions. These constants can be obtained directly from the actual StepData path words; no particular unrecorded radius is assumed. On the cover, a swap incurs one conjugate plaquette; path angles therefore obey the triangle inequality with no assumption about torus holonomy. For \(\eta=D\max_{f\in S_p}\theta(U_f)\le1/100\), every such loop has angle at most \(\eta\).

Use the anchored pair/order RMS bound with both RMS inputs at most \(\eta\). It bounds minimizing-frame chord by \(4\eta/\sqrt{1-2\eta^2}\le5\eta\), hence angle by at most \(8\eta\); fallback angle is at most \(\eta\). A connector is within \(17\eta\) of its actual centered route: two frame errors plus its displaced-route comparison. Every candidate is in this same cap of radius below \(\pi/2\). The normalized quaternion mean in the best branch stays in the cap (positive projection onto its center, normalization can only increase it), and fallback uses a candidate directly. As a result every original tag selection yields \(\theta(Q_p)\le \eta+4\cdot17\eta=69\eta\). No selection of lucky tags is used. The arguments use the original local price/branch definitions and centered transport; no approximation to the actual tilted law is substituted.

Since \(\theta^2\le(\pi^2/2)\,\mathrm{price}\), the good case yields \(\mathrm{price}(Q_p)\le(69^2\pi^2/4)D^2\sum_{f\in S_p}\mathrm{price}(U_f)\). If the threshold fails, one fine face has price at least \(2/(10000\pi^2D^2)\), so the trivial bound \(\mathrm{price}(Q_p)\le2\) gives in **both** cases
\[
 \mathrm{price}(Q_p) \le 10000\pi^2 D^2\sum_{f\in S_p}\mathrm{price}(U_f).
\]
Let \(J\) bound the multiplicity with which a physical fine face can belong to these stencils as the coarse plaquette ranges over the whole plane-orientation family. For translates of one finite stencil \(J\) is at most its size as a list of relative fine face positions: a given offset can match any physical face for at most one coarse translate. A phase-dependent collection can instead use the sum of all its stencil-list sizes, or compute the exact multiplicity. This argument does not require the lifted **measure** to be shift invariant.

## 3. The actual averaged plaquette moment is positive in a documented domain

The native stripe changes **all** plane-(0,1) plaquettes, one per coarse site, and no others. Summing pointwise before expectation, with \(v/N_c^4=81\), yields
\[
  \frac1{N_c^4}\sum_{p:(0,1)}E_{\rm pre}\tau(Q_p)
  \ge 1-81\,J\,10000\pi^2D^2\frac{2(C+6\log\beta)}{\beta}.
\]
For example with \(\kappa=1/2592,B=10\), a reproducible, conservative threshold for a lower bound \(1/2\) is \(\beta_W=2^s\) with \(2^s\ge324\,J\,100000D^2(154+6s)\). The right-hand budget is integer; after this threshold the bound holds at all larger \(\beta_W\), since the pressure envelope decreases. It can be numerically weak. The proof controls the original positive prelaw, not a flat gauge substitution.

Consequently the quartic coefficient of \(C_{\rm stripe}(k)=\log H(I)-\log H(V)\) is at least \(h^2 N_c^4/256>0\) for a nonzero stripe at those bare couplings. Together with the separately verified finite remainder this implies a positive contrast for sufficiently small **auxiliary** \(k\) at fixed \(\beta_W\). It does not say that the actual StepData noise \(k\) is that small, prove either full reset residual on its physical face, or pay signed later-body normalization. In particular \(\beta_W\) and \(k\) must not be interchanged.

Independent exact review checked the pressure sign, Haar and Pf bounds, all-branch constants and local counting; it found only scoped first-law evidence. The alternative per-plaquette cutoff with an explicit box uses the more conservative Haar constant 24 and is documented in [the direct curvature replay](ward_B08_prelaw_direct_curvature.md).
