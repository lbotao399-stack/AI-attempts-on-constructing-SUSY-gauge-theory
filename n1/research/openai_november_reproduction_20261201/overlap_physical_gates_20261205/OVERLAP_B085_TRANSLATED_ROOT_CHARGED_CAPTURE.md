# Translated literal roots recover charged capture without changing the original integrated top normalization

Same #325 actual AP gauge/fermion trajectory and physical retuning \(m_N=0\). This is a positive **proof decomposition** of the original full physical source integral. It is not permission to replace the fixed original-root conditional Wilsonian action at each individual gauge field. It bypasses the explicit one-root miss on certified sparse fields but does not assert those fields occupy most of the actual ambient law.

## Exact translation normalization and root-hit count

Let \(s\) range uniformly over all periodic translations of the fine lattice, and let \(Q^s\) be the translate of the original nested \(Q_b\), with the actual AP sign if a translated block straddles the canonical seam. On spinors the AP translation is unitary, with the usual site sign, and its doubled/forward wrap is a scalar which cancels in \(P^s\) and in separated common source translation. Write \(T^s=c_b^{r/2}\mathrm{Pf}(C(D+\tau (Q^s)^\ast Q^s))\). Exact translation covariance of D, W and Haar gives
\[
 \int W T^{\rm av}=\int W T^0,\qquad
 T^{\rm av}(U)=\mathbb E_s T^s(U).
\]
Thus introducing this auxiliary uniform counting index is an exact identity for the original top normalizer, not a new mass/coupling or physical statistic. It is not a pointwise equality of positive densities.

In a common fine gauge compare actual U and reference U_ref which differ only on k microscopic positive links, with their inverses counted by those link labels. For each fixed relative leaf position, its original rooted translated path has length at most Cb. Uniform translation sends each specified path step through every fine link of its direction exactly once; hence the probability of a hit on any altered edge is at most \(C b k/V\), \(V=N^4\). If no hit, the transports agree exactly, including the AP sign, and otherwise their difference is uniformly bounded. Averaging over leaves, with their actual equal row normalization \(b^{-2}\), proves
\[
 \mathbb E_s\|Q_U^s-Q_{\rm ref}^s\|_{\rm HS}^2
 \le C r_{\rm top}\, b k/V
\]
where \(r_{\rm top}\) is the fixed terminal dimension (the enlargement to spin/color changes only a constant). This is geometric and applies to arbitrarily large angles on edited links, not independence or a marked gauge law. If there is also diffuse reference mismatch of link distances \(a_e\), the same argument plus Cauchy along the true path gives
\[
 \mathbb E_s\|Q_U^s-Q_{\rm ref}^s\|_{\rm HS}^2
 \le C r_{\rm top}\big(bk/V+b^2\textstyle\sum_e a_e^2/V\big).
\]
Here the k marked edges use the bounded hit estimate, and on paths avoiding them use \((\sum_{\rm path}a_e)^2\le Cb\sum_{\rm path}a_e^2\). This also makes clear that a total plaquette energy bound does not imply the required common-gauge diffuse link bound.

## Captured positive top dominates on most translated roots

Suppose the actual Hermitian \(H_D=\gamma_5D\) has a fixed-dimensional low Riesz cluster \(\Pi\) with singulars at most \(s_*\), \(s_* N\to0\), high inverse \(O(N)\), and it is close in projection norm to a reference cluster captured by every \(Q_{\rm ref}^s\) with a uniform fixed lower singular value. This holds in the compensated flat toron reference (charged AP plane-wave alias overlaps independent of block translation), and in its stable sparse near-toron variants by the genuine low/high spectral estimate. When \(bk/V=o(1)\) and the diffuse bound is \(o(1)\), Markov applied to the exact hitting count implies that all but an o(1) fraction of shifts capture the **same actual** \(\Pi\) with a uniform positive margin. On those shifts the actual high/low Schur gives
\[
 T^s(U)\ge c\,p_D(U)\prod_{\rm pairs}(\tau/\sigma_j)
\]
with the original stable \(\tau\asymp1/N\). Since every other \(T^s\ge0\), this lower remains true for \(T^{\rm av}\) up to a factor \(1-o(1)\). Thus the actual original-clover pole estimate, with translated literal origins as in the preceding note (complete physical integral unchanged), gives on this fixed physical field event
\[
 \text{original low raw contribution}/Z_{\rm top}
 \le C d\,\mathbb E_{W T^{\rm av}}
   [\mathbf1_{\cal E}(N s_*)^{d/2-1}]
\]
in exact original normalization. For a nontranslation-invariant event interpret it inside the exact average decomposition of the original full numerator; no identity for the origin-only restricted integral is claimed. True physical untwisted singular strata have zero two-row raw coefficient by both the divisible-by-four index and even chiral nullity theorem, without detector assumptions there.

This quantitatively repairs the explicit fixed-root miss of the previous note on that configuration class: it has \(k=O(N^{1/3})\), no diffuse mismatch, stable true rank-eight low cluster, and almost every shift misses the deliberately selected root carrier support. Even arbitrary orientation \(k=O(N^2)\) sparse edits are geometrically harmless **for this averaged capture** if the actual physical low cluster is stable against them. Count alone does not prove physical spectral stability. The mechanism cannot be used to identify the original fixed-root conditional Wilsonian action or to claim that actual sparse exteriors occur with enough normalized mass. Ambient dense non-Abelian support and extended charged AP pole coverage outside this class remain open.


## Reference-free sufficient capture test from the actual covariant kinetic energy

The same shift average also gives a gauge-covariant criterion that does not use any reference field. Let \(\nabla_U\) be the actual fine nearest-neighbor covariant differences with the full AP sign. For any spinor ψ and actual translated root partition,
\[
 \|\psi\|^2-\|Q^s\psi\|^2
 =\sum_B\frac1{2b^4}\sum_{x,y\in B}
 \|T_{s,x}\psi(x)-T_{s,y}\psi(y)\|^2 .
\]
The rooted spin transport already includes any common AP continuation. Covariantly telescope each leg of the difference to the block root and use Cauchy along its actual path of length O(b). This bounds the right side by \(C b\sum_x\sum_{e\in\gamma^s_x}\|\nabla_U\psi(e)\|^2\). The total actual path length is at most \(C bV\), so uniform translation of the geometry spreads its expected edge occupancy to \(O(b)\) per fine edge. The bound is configurationwise, for the same fixed U and ψ before any true weighted gauge average:
\[
 I-\mathbb E_s P^s_U\preceq C b^2\,\nabla_U^\ast\nabla_U .
\]
For a fixed-rank actual low projector \(\Pi\), the mean missed trace is therefore \(\le C b^2\operatorname{Tr}(\Pi\nabla_U^\ast\nabla_U\Pi)\). If this goes to zero, almost all shifts capture by trace Markov and the exact averaged top proof above, even without a sparse reference. This asks for an actual low-mode covariant kinetic trace at the macroscopic scale, not just a small Dirac eigenvalue: Pauli curvature terms can cancel kinetic energy, and the known global plaquette pressure is far too weak at \(b\asymp N\) to infer this threshold. It is a genuine reference-free detector criterion, not an assertion about actual ambient low modes.

Auxiliary checker check_translated_root_capture_incidence.mjs replays 8 monotone path lengths, exact all periodic shift step occupancies, and their union hit bounds in two finite four-dimensional volumes. The AP crossing sign is common for both compared histories and does not change path-hit incidence.
