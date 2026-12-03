# Native radial curvature packet: relative AP kinetic estimate on an increasing clock

Use the original near-pole strip \(m\ge-.48/\beta,\ |m|\lesssim\beta^{-1}\), \(\beta=4\log N\), all admitted periods and physical seams. Use the [native Fisher variance](ODD_NATIVE_FISHER_VARIANCE.md), [fermionic shear](ODD_NATIVE_RELATIVE_FERMION_HALF_DENSITY.md), [axial-tree Clifford and omission proof](ODD_NATIVE_AXIAL_TREE_AP_CLOCK_SUPPLIER.md), and the physical fixed-patch Maxwell law in [all_period_angular_ward.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/all_period_angular_ward.md#the-complete-fine-law-on-the-angular-good-event).

This is a modified odd packet with the *same actual radial curvature amplitude*, not a claim about the linear one-color Clifford packet. From the coherent path-average let \(M=|B_L|\), scalar, gauge invariant, bounded by 1. On the same slice and at the same root let \(P=iP_1P_2P_3\) be the complete normalized axial-tree Clifford blade of radius \(L\) (real gauge-covariant orthonormal rows), so \(P=P^\dagger,\ P^2=1\). Use \(O=M P\); it is odd selfadjoint and \(O^2=M^2\) exactly. In actual AP normalization
\[
 C(0)=\mathbb E_{\rm phys}M^2\ge c/(\beta L^4)
\]
for \(1\ll L\le\beta^{1/5}\), by native Fisher variance. The radial absolute value is a bounded continuous multiplier; no differentiability at zeros is used.

## Remove the curvature-amplitude square-root commutator

Write native \(T=A^{1/2}K A^{1/2}\), \(B=A^{1/2}T^{N-1}A^{1/2}\), \(Z=\operatorname{Tr}(BK)\), with the AP trace and Gauss projection unchanged. Let \(S\) denote the union of all spatial links in the two packets; \(|S|=O(L^3)\). Write \(J=K_S^{1/2}\), \(D=K_{S^c}^{1/2}B^{1/2}\); packet multipliers commute with the spectator kinetic factors. Use \(O'=F^{1/2}OF^{-1/2}\), so \(A^{-1/2}O'A^{1/2}=O\) exactly and its positive mixed AP norm at \(1\) is \(\|J P M D\|_{\rm HS}^2/Z\). Instead of commuting \(J\) with \(M\), use
\[
 JP M D = P J M D + [J,P] M D .
\]
The norm of its first term is exactly \(\|J M D\|_{\rm HS}\) because \(P^2=1\). There are no cross-color Clifford terms to control. Since \(M\) commutes with \(A\) and is gauge invariant,
\[
 Q:=\|J M D\|_{\rm HS}^2/Z
 =\operatorname{Tr}_{\rm phys}(T^{N-1}M T M)/Z
 =\mathbb E_{\rm phys}(M_0 M_1).
\]
This is the literal neighboring-slice gauge multiplier in the original Wilson–Majorana AP law, with no fermion pin. In particular \(0\le Q\le C(0)\) by positive transfer Cauchy–Schwarz (or log convexity); time translation and scalar gauge invariance give
\[
 C(0)-Q=\tfrac12 \mathbb E_{\rm phys}\big[(M_1-M_0)^2\big].
\]
No equality of the actual unintegrated Pfaffian and a positive density is asserted. This regulated observable is bounded, and so the smooth clipping comparison transfers it with exponentially small error on the near-pole strip.

Set \(h=\beta^{-10}\), \(\Omega=\prod_{i\in S}[(1-h)K_i+hI]^{1/2}\), and \(\delta=\sqrt{\log\beta/\beta}\). On the unmarked blade \(P\), the existing axial tree recursion gives \(\|[\Omega,P]\Omega^{-1}\|\le C L\delta\) as \(L\delta\to0\). Apply this operator bound only to \(\Omega M D\), not to the unmarked state:
\[
 [J,P]M D=[\Omega,P]M D-(\Omega-J)P M D+P(\Omega-J)M D.
\]
For both \(Y=M\) and \(Y=P M\), the genuine omission estimates give
\[
 Z^{-1/2}\|(\Omega-J)Y D\|_{\rm HS}\le C\beta^{3/2}\sqrt{h |S|}\,e^{C h |S|}.
\]
Indeed \((\Omega-J)^2\le\Omega^2-K_S\) in the central kinetic basis. Expand the latter by retained subsets and drop the negative full-\(K_S\) coefficient in the positive Hilbert–Schmidt pairing. The omitted traces with \(Y=M\) are bounded scalar gauge marks in the pinned unmarked vacuum; for \(Y=P M\) there are still at most three pin rows at each end. In the actual pinned Wilson–Majorana Grassmann expansion the two scalar factors \(M\) have sup norm at most one; on the good pinned fiber the existing Wick bound is \(C\beta^3\) times the positive pinned vacuum, and the same ordered-row absolute cofactor estimate handles the bad exterior. The factor \(M\) does not change source rank or any raw signed normalization. Thus the bound follows from \(C\beta^3 C^{|J_{\rm omit}|}Z\) for real omitted traces, exactly as for the axial blade alone. This uses \(|S|=o(\beta)\); the rare omitted teeth are a computational estimate, not a modified physical kernel.

Consequently
\[
 Z^{-1/2}\|[J,P] M D\|_{\rm HS}
 \le C L\delta\sqrt{Q}
       +C(1+L\delta)\beta^{3/2}\sqrt{h|S|}\,e^{C h|S|}
 \le \sqrt{C(0)}\,O(L\delta+\beta^{-3}L^{7/2}).
\]
The last bound uses the actual Fisher variance. This is a relative kinetic estimate for the blade-only commutator; it does not claim a small \([K^{1/2},M]\) or \([K^{1/2},O]\) on generic weights. It is adequate for the full normalized one-step trace.

## Native positive-time increment from a diagonal Maxwell limit

At any fixed integer \(L\), the union of all plaquettes and connectors in the two adjacent slice marks is a fixed finite patch. Align the two root colors by the actual temporal link (which drops out of their scalar norms). The sealed fixed-patch theorem gives the joint Maxwell law for the scaled transported face vectors, with uniform moments sufficient to pass their quadratic moments on the positive good event. Bounded marked differences on the raw exception, even multiplied by \(\beta\), cost \(O(e^{-c\beta^2})\) in original signed \(Z\) units. On the good event \((M_1-M_0)^2\le|B_L(1)-\operatorname{Ad}U_{\rm time} B_L(0)|^2\), with both rooted path averages present. The Maxwell limit of the latter after multiplication by \(\beta\) is bounded by \(C L^{-5}\). In fact, with \(\cosh E(k)=1+\tfrac12\sum_i|\widehat k_i|^2\), both time translates of the linear magnetic \(12\) curl give, apart from the fixed color/action factors, the integral
\[
 \int_{[-\pi,\pi]^3} |\widehat w_L(k)|^2
 (|\widehat k_1|^2+|\widehat k_2|^2)
 \frac{1-e^{-E(k)}}{\sinh E(k)}
 \frac{dk}{(2\pi)^3}
 \ \le\ \sum_y\sum_{j=1,2}|\Delta_j w_L(y)|^2
 \ \le\ C L^{-5}.
\]
Here the first ratio is \(2/(e^{E}+1)\le1\), the zero mode has zero curl, and the finite-period second Maxwell time image vanishes in the fixed-patch limit. This is only use of Maxwell, via the original fixed-patch convergence; no polynomial growing-patch approximation is assumed.

For each integer \(L\) take a cutoff threshold beyond which the exact \(\beta\)-scaled increment bound is at most \((C+1)L^{-5}\), uniformly on the stated strip (or along any one admissible mass sequence). Increase thresholds when necessary so the diagonal choice \(L=L(N)\to\infty\) obeys \(L\le\beta^{1/5}\). Then
\[
 Q\ge(1-C/L) C(0)
\]
at the true physical neighboring clock. This argument gives an unspecified increasing scale; it supplies no quantitative Maxwell calibration up to \(\beta^{1/5}\).

Finally the axial-tree fermionic half-density error for \(P\), multiplied by \(M\), is relative to \(\sqrt{C(0)}\). On the padded spatial tree box, all relevant face chords are at most \(C_M\sqrt{\log\beta/\beta}\) with complement probability \(O(\beta^{-M})\) in the actual positive equal-time law, by original unmarked one-face exponential tails. Deterministic ribbon/covariant-gradient control gives the shear at most \(C M(|m|+L^{-1}+L\delta)\) there for the three-row product; outside, its squared expectation is \(O(\beta^{-M})\) by the bounded one-body condition number and bounded mark. Log convexity transfers both shear orderings to each AP split in units of \(\sqrt{C(0)}\). At \(L\le\beta^{1/5}\), \(L\delta=o(L^{-1})\) and the omitted error above is smaller. Therefore the ordinary AP \(C(1)\) for selfadjoint \(O=M P\) obeys \(C(1)\ge(1-C/L)C(0)\); the integral-clock loss inequality yields \(C(t)\ge c C(0)\) for \(0\le t\le c' L\). Exact numerator and denominator have stayed on the same original history.

This is a genuine relative growing near-pole clock for the gauge-curvature-weighted radial packet. The original normalized unit-amplitude axial blade already has a faster shorter clock by a different estimate. This does not prove the corresponding one-color linear packet's weighted commutator, does not put \(L\) at a known power of \(\beta\), and does not control \(N/3\), the tuned history, or X3 closure.
