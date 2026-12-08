# B02: the known cutoff negative squares are supported on exponentially rare massless profiles

This concerns the two particular sharp half-orbit neighborhoods used for the [native massless negative-square construction](b02_massless_native_negative_square_1900.md). It does not infer complementary reflection positivity. The measure is the original \(m=0\), \(\beta=4\log N\), AP adjoint-overlap measure with both cuts, all Haar variables, Wilson action and the positive-type collar.

Let \(A_N\) be the union of the two positive-half orbit neighborhoods of link radius \(\delta_N\le c/N\) about the prepared profiles. In [the seam pressure construction](b02_massless_native_seam_pressure_1900.md) each profile has only a bounded number of exceptional time slices (the two prepared boundaries and pulse support). Outside them the prescribed spatial plaquettes are identities. For \(U\in A_N\), every internal spatial plaquette on a nonexceptional slice therefore has \(\phi(U_p)\le C\delta_N\), with \(\phi\) the \(SU(2)\) conjugacy angle. This uses the bi-invariant metric to multiply the four link discrepancies after a single profile-fitting gauge transform; \(\phi\) then does not change upon undoing it. The same set of admissible slices can be used for both branches by deleting their union of exceptional slices.

Choose one spatial axial direction \(j\) and take just those internal purely spatial plaquettes in its nonwrapping chart with time in these slices and one specified other spatial orientation. There are at least \(c_0 N^4\) of them for large \(N\): there are \(N/2-O(1)\) clock slices and \((N-1)N^2\) nonwrapping base sites per slice. Under the single axial Haar chart their complete oriented matrices are independent prior to including the likelihood. Under the auxiliary one-plaquette \(2\beta\) Wilson tilt the angle density is bounded by \(C\beta^{3/2}\phi^2\) for \(0\le\phi\le C\delta_N\). Thus the probability of this band is at most \(C(\sqrt{\beta}\,\delta_N)^3\). Apply the four-factor pressure-normalized Hölder argument of [the native template bound](x3_native_coherent_template_entropy_0842.md), with the event retained in the one axial chart. This uses the actual native massless partition lower bound, not a positive-mass comparison:
\[
 \mu_0(A_N)
 \le e^{CN^4}\left[C(\sqrt{\beta}\,\delta_N)^3\right]^{c_0N^4/4}
 \le \exp[-c_1N^4\log N].
\]
Here \(\mu_0(A_N)\) is its unconditional probability as seen in the original full law, equivalently the positive-half marginal. The estimate is not uniform in a pinned opposing half.

For the conditional reflection operator \(K\) between equal reflected half marginals, \(\|K\|_{2\to2}\le1\) by conditional Cauchy–Schwarz. Let \(P_A\) multiply by \(1_{A_N}\). For any two probes,
\[
 |\langle F,KG\rangle-
   \langle(1-P_A)F,K(1-P_A)G\rangle|
 \le \|P_AF\|_2\|G\|_2+\|F\|_2\|P_AG\|_2.
\]
In particular if both native \(L^2\)-normalized probes have essential sup norm \(\exp[o(N^4\log N)]\), the entire profile contribution, including the cross terms, decays exponentially in \(N^4\log N\). Uniformly \(L^2\)-equiintegrable normalized sequences also give a vanishing contribution, without a specified rate. The sharply localized witnesses can have divergent normalized sup norm and are not subject to this argument; nothing reverses the exact signed square theorem. General \(L^2\)-operator cross deletion would need a nontrivial **conditional** bound given the opposing half (or an independent weighted operator estimate). No change to the canonical ledger.
