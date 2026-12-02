# Exact predictor-displacement comparison through a normalized Wilson layer

Use the incoming-only normalized-kernel setting of [native covariance transport](RG_NATIVE_MULTILEVEL_COVARIANCE.md). For unit quaternion predictors \(Q,Q'\), the one-link kernel relative to Haar is \(k_Q(V)=e^{\kappa\langle V,Q\rangle}/Z(\kappa)\); define \(d=|Q-Q'|\) and \(a=Z'(\kappa)/Z(\kappa)\). Quaternion rotational invariance and the identities for \(|2Q'-Q|\), \(|(Q+Q')/2|\) give exactly
\[
 1+\chi^2(k_{Q'}\|k_Q)=Z(\kappa\sqrt{1+2d^2})/Z(\kappa),\quad
 \int\sqrt{k_Qk_{Q'}}=Z(\kappa\sqrt{1-d^2/4})/Z(\kappa),\quad
 {\rm KL}(k_{Q'}\|k_Q)=\tfrac12\kappa a\,d^2 .
\]
KL adds over independent links, while \(1+\chi^2\) and the affinity multiply. Thus the squared difference between expectations of a bounded real mark is at most \(\|f\|_\infty^2\sum_e\kappa_e a_e d_e^2\) by total variation/Pinsker, or at most \(\operatorname{Var}_{Q}(f)[\exp(\sum_e\kappa_e d_e^2)-1]\) by centered Cauchy and \((\log Z)'\le1\); it is always bounded by \(4\|f\|_\infty^2\). Apply this before the redraw bound at an upstream layer, keeping the actual upstream predictor change even for hard tags.

For gauge-invariant marks the sum can be minimized over site-gauge alignment of \(Q'\) to \(Q\); the transformed kernel is the pushforward of the same outgoing law, so its expectation does not change. Exact tag mixtures are allowed: couple the two discrete tag choices arbitrarily and compare the augmented laws with their common coupling measure, then discard the tags. The KL of the marginal is bounded by the coupling-average component KL by conditional Jensen (equivalently the convexity of \(s\log s\)); for invariant marks the gauge alignment may be chosen componentwise. No assumption of continuity across tags is necessary. To bound the actual displacements still needs detailed native tag matching or geometry. For two same-endpoint pure path transports with a relative loop tiled by \(A\) plaquettes, telescoping its plaquette factors yields squared displacement at most \(A\sum_p|U_p-I|^2\); sums of candidate transports require control of their normalization separately. This is not a proof of the common RG trajectory.
