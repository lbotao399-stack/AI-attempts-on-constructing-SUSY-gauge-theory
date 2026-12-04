# Packed native Pfaffian pairs with certified conditional variance removal

Use the original positive **pure Wilson proposal** and carry a column vector \(F\) of original oriented undivided raw Pfaffian, AP source/cofactor and contact marks. The physical ratios still divide by the exterior-averaged signed vacuum; a same-field second moment below is only a variance measurement, not a replacement for an independent-history Ward product.

## Dense compatible packing and exact local operator

In a fundamental torus of extents \(N_1,N_2,N_3,T\ge 4\), use pairs of oriented direction-1 spatial links with identical spatial start and times \(3j,3j+1\) for \(0\le j<\lfloor T/3\rfloor\). In each of the two transverse positions use \(0,2,\ldots,2(\lfloor N_i/2\rfloor-1)\), and use all longitudinal positions. The chosen transverse sites form independent sets on the actual periodic cycles, including odd cycles. The final used time is at most \(T-2\) and the wrap distance to zero is at least two. A plaquette contains two parallel direction-1 edges only when their transverse or temporal start points differ by a unit; time-adjacent selected links occur only inside one pair. Thus no plaquette couples distinct pairs. The number of pairs is
\[
 K=N_1\lfloor N_2/2\rfloor\lfloor N_3/2\rfloor\lfloor T/3\rfloor,
\]
or \(139968\) at \(36^4\). All AP signs stay in the fermion polynomial; no AP gauge action change is made.

Condition on the exterior \(e\) of the whole pack. For every actual exterior, the positive conditional Wilson law is a product of these \(K\) exact native two-link laws; the frozen Wilson term is a common factor. The shared Pfaffian/cofactor **does not** split. Let \(\mathcal P_iF\) average only the \(i\)-th pair, with all others fixed. It computes the original signed raw polynomial at the sampling field by the [paired disk contraction](WARD_NATIVE_PAIRED_DISK_GRAM.md). For products \(F_i F_j\) use the same native gauge pair and two Grassmann copies. Conditional normalizers are positive **pure gauge** constants only. Starting from original positive pure Wilson draws avoids the need to sample the exterior at any modified density; that marginal includes the product of conditional gauge partitions automatically. No conditional fermion determinant is divided out anywhere. A singular reference can use the direct polynomial, rather than a divided Schur formula.

## Averaging cheap single-pair contractions has a guaranteed PSD gain

For each draw take a uniform random \(q\)-subset \(J\) of the \(K\) pairs independently of the link coordinates, with \(1\le q\le K\), and use
\[
 F^{[q]}=\frac1q\sum_{i\in J}\mathcal P_i F .
\]
This takes \(q\) **single-pair** contractions for the whole multivariate estimator, not one high-dimensional \(q\)-pair contraction. It is unbiased for each raw average under the original Wilson law. Write \(F_\varnothing=\mathbb E(F\mid e)\) and \(G_{\rm pack}=\mathbb E[(F-F_\varnothing)(F-F_\varnothing)^T]\). Matrix covariance includes both original gauge draws and the independent index choices. Then
\[
 \operatorname{Cov}(F)-\operatorname{Cov}(F^{[q]})
 \succeq \frac{2-1/q}{K}\, G_{\rm pack}.
\]
For \(K=1\) this is equality. More precisely, let \(\mathcal Q_i=I-\mathcal P_i\) and \(F_S=(\prod_{i\in S}\mathcal Q_i)(\prod_{i\notin S}\mathcal P_i)F\). These are orthogonal conditionally on \(e\), by the exact product law and projection identities. With \(M_S=\mathbb E[F_SF_S^T]\) and \(p=|S|/K>0\), the exact gain is
\[
 \sum_{S\ne\varnothing}\left[2p-p^2-\frac{p(1-p)(K-q)}{q(K-1)}\right]M_S
\]
for \(K>1\). Indeed the \(S\)-component multiplier is \(1-X/q\), where \(X=|J\cap S|\) is hypergeometric. The loss \(1-(1-X/q)^2\) is nondecreasing in \(X\); couple nested \(S\)'s to see its minimum expectation is at \(|S|=1\). This minimum is \((q/K)(2/q-1/q^2)\). All spectral weights here are squared **raw** mark fluctuations; matrix positivity does not require positivity of the Pfaffian. Equality in the lower bound is possible for a raw mark with only one active pair component, so product-law independence alone does not ensure an order-one variance reduction at small \(q\).

For \(q=1\), an immediately measurable exact directional or matrix receipt is
\[
 \operatorname{Cov}(F)-\operatorname{Cov}(F^{[1]})=
 \frac1K\sum_i\mathbb E[\operatorname{Cov}(F\mid \text{all links except pair }i)]
 =\tfrac12\,\mathbb E[(F-F') (F-F')^T].
\]
Here on each same exterior draw only the single random pair is redrawn from its exact pure Wilson block law in \(F'\); both marks keep the full other links and original AP seam. Alternatively compute the local covariance directly by the paired disk Gram and take its exterior average. For general \(q\), averaging the \(q\) one-pair covariance receipts lower-bounds the gain by the \(q=1\) result; the exact conditional formula gives the sharper guaranteed bound above. As another option, integrating a random \(q\)-subset **jointly** has gain \(\sum_{S\ne\varnothing}(1-\binom{K-|S|}{q}/\binom Kq)M_S\succeq(q/K)G_{\rm pack}\) but may require a multivariate Pf contraction. These claims are mathematical results for the actual signed marked polynomials under the original proposal, not sign assertions for any physical mean or bounds on the signed signal-to-noise ratio. Certified approximate disk contractions have their pointwise errors added before forming exterior intervals. No proof requires a product of independent single-pair Pfaffians or assumes that multi-pair Pfaffian interactions vanish.

[Exact packing, coefficient and signed fixture replay](check_ward_native_packed_pair_variance.mjs).
