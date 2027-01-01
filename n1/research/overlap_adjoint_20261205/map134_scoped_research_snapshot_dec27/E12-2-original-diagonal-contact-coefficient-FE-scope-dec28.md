# Original E12 contact distribution: exact flux coefficient, derivative-contact gap and FE scheme scope

Signed /root/np_coefficient_rg, Dec28. Review-only reduction on original Common physical functional with its full corrected products. Primary frozen Map1.33 catalog e1e9b4343ae43eeed4bd78cb52805b69ff05d4eb (same E12 in Map1.34), FE674823e519b703f01a1f50f78ac91f3258a65b38 Theorem1, Theorem2(18), Corollary2 and §5 limitations; Symmetry3d37f7dc… physical local q Ward and current conservation; Expansion d30933… separated local expansion and norm. Dec7 full original source Legendre proof commit93722429… . Companion exact all-word FE identity. This clarifies what the new FE scalar/contact calculation actually pays and where the *unrestricted original supercurrent* gate remains.

## 1. Binding original FE result already present

FE §3(13),(14b) retains the exact scalar of a renormalized equation, not zero by centered null. FE Theorem1 identifies the physical null quotient at every finite dimension, including arbitrary local polynomial multipliers, with the free null dimension; its separated statements include the original corrected scalar. FE Theorem2(18) gives at every fixed list of allowed local fields, with their coincidences and separated admitted spectators, the exact **aggregate** identity up to \(O(a_N^{1/20})\):
\[
 T_N(V_N O_1\cdots O_m)
  = \delta^{V_N}_f T_N(O_1\cdots O_m)
     +\mathsf n_N(V_N;f)T_N(O_1\cdots O_m)
     + \sum_{J\ne\varnothing}\pm c_N(V_N;O_J)T_N(O_{J^c})+\text{error}
\]
when paired with the permitted W. Both original gauge and gluino equations and their literal deletion signs occur; total contact dimensions are bounded as in (18). Corollary2 applies to the actual divergence of the physical \(J^u\) channel. The **original FE §5 explicitly does not establish** separate formulas/limits for the individual c_N and bare variation pieces; only their aggregate with the physical product converges. Nor does it show that the limiting contacts are local fields of the form \(T(C_JO_{J^c})\), removable by a local change of scheme. Measured/elementary overlapping spectators are excluded there.

Our companion exact all-word identity for the original FE multiplier \(P_j(CD\psi)_j\), with the complete \(L=C(1-D)C^{-1}\) contact and lower multiplier scalar/polynomial, is a useful explicit microscopic source supplier for (16)–(18). In particular the true empty-word affine equation traces and their centered correction are now explicit for Laplacian/clover stencils. It does not magically upgrade the already correct aggregate (18) to convergence of all its terms or identify the actual original supercurrent's other gauge/fermion contact pieces. The separated preservation of the literal compensated FE class is already consistent with FE Lemma2(b)/Theorem1 and the original physical normalization; the new finite all-word derivation adds no claim of unrestricted local continuum contact coefficients.

## 2. Exact diagonal coefficient fixed by physical flux, and what remains

For one fixed physical local generator O and fixed separated word W, form the actual distribution (original corrected products)
\[
 \mathcal D(x,y;W)=\omega\big(\partial_{x^\mu}T(J_\mu(x)O(y))\,W\big)
\]
with J written to the left of O. Restrict to a compact region whose x,y supports are separated from W. Original conservation at separated points implies its support in x=y. In the relative coordinate \(z=x-y\), any such finite-order distribution is a finite sum of derivatives of the diagonal delta with coefficient distributions:
\[
 \mathcal D(z,y;W)=\sum_{|\alpha|\le k}\partial_z^\alpha\delta(z)\,C_\alpha(y;W)
 \tag{1}
\]
locally, with the finite k permitted by the actual joint distribution order. This is a distribution-theoretic statement, not a claim that every \(C_\alpha\) is already a field in the original physical generating algebra. For clarity, the usual proof uses a cutoff equal one near z=0 and Taylor expansion of test functions in z to order k; if all those jets vanish, insert a scaled cutoff and use the finite-order seminorm and compact support on z=0 to show the distribution on the remainder is zero. Thus relative jets uniquely read the coefficient distributions.

Choose a fixed compact cutoff χ(z)=1 near zero, supported so x,y remain away from W. Testing (1) with χ(z) f(y) gives exactly \(C_0(f;W)\), no other relative derivatives. Integration by parts in x gives
\[
 C_0(f;W)=-\int dxdy\,(\partial_\mu\chi)(x-y) f(y)\,
                         \omega(T(J_\mu(x)O(y))W).
\]
The derivative shell is disjoint from O and W. By the actual same physical flux identity, in the declared convention \(qE=J_\mu(\partial_\mu F)E\) this is precisely
\[
 \boxed{\ C_0(y;W)=-\omega((qO)(y)W)\ } .
\]
The minus is from distributional divergence; other current/word-order conventions must be converted consistently. Thus the original **zero relative jet** of the single-supercurrent divergence contact is fixed by its already established physical transformation, on the scope of local O of Symmetry. No independent finite bare source coefficient or scalar fit enters this flux.

For \(\alpha\ne0\), the unique coefficient reader is \((-1)^{|\alpha|}\chi(z)z^\alpha/\alpha!\). After integration by parts its derivative has two parts: a separated shell from \(\partial\chi\), and the interior term \(\chi\,\partial z^\alpha\), which overlaps the original O insertion. The second term is the actual coincident joint source distribution; the separated OPE/flux alone cannot evaluate it. The new explicit FE scalar/slot contact accounts for its literal FE arms but never replaces the full original interacting normalized overlap/Legendre source and all compact local subtractions. This is the precise local higher-relative-jet supplier still missing, already for one generator; for allowed composite products there are additionally partial diagonals and their nested source partitions.

## 3. Exact local scheme-freedom lemma if and only if its needed local coefficients exist

If the higher coefficient distributions in (1) have been shown to be represented by actual local fields \(\mathcal C_\alpha(y)\) in the original algebra, with the controlled dimensions and exact scalar compensations, their derivative contacts may be shifted by the following literal local scheme change to the current-product distribution:
\[
 \Delta T_\mu(JO)(x,y)=
 -\sum_{\substack{\alpha\ne0\\\alpha_\mu>0}}
     \frac{\alpha_\mu}{|\alpha|}\,
       \partial_z^{\alpha-e_\mu}\delta(z)\,\mathcal C_\alpha(y).
 \tag{2}
\]
Summing the divergence in x gives exactly \(-\sum_{\alpha\ne0}\partial_z^\alpha\delta(z)\mathcal C_\alpha(y)\). The coefficients have no x derivative at fixed y; \(\sum_\mu\alpha_\mu/|\alpha|=1\). This elementary local scheme shift leaves the zero jet \(C_0\) and all separated products unchanged. In particular it preserves the already fixed physical transformation normalization (any flux cutoff is constant near O). Its graded/source generalization must retain the exact original source order and higher partial-diagonal partition labels. Importantly, the **premise** is locality in the actual field space with its original normalization, not merely numerical distributions \(C_\alpha(y;W)\) for each W; defining a different counterterm for each spectator would violate the gate.

Thus (2) is an exact mathematical mechanism for the improvement/scheme clause of E12, not proof of its missing premise. Our all-rank compensated FE source identity gives explicit finite source changes and separated preservation for the literal FE class, but does not establish the original full coefficients \(\mathcal C_\alpha\) or the corresponding higher-composite subtraction/normalization. The frozen E12 requires the renormalized collision contact distribution for every generator and composite, the intended full transformations with exact coefficients/signs/mixing, and scheme freedom preserving physical normalization. The zero-jet flux and aggregate FE result are substantial partial suppliers; the actual higher local coefficients and arbitrary overlap source comparison still hold the gate. No score claim.
