# Source-resolved spectral occupancy on the same two-step complement

This is a computable refinement of [the same-contour first-lift spectral trim](hit_joint_spectral_trim.md) for a real named source coefficient. It preserves the original two tagged kernels, first-lift weight, physical scalar denominator and ordered source/contacts. Neither a numerical physical moment nor C15 completion is claimed.

## Actual source wedges can tell whether a near-zero minor is dangerous

After eliminating only the certified first lift, use the actual retained skew \(S\) and actual ordered retained source legs of each term. For a term removing \(2k\) positions write its exterior source vector as \(w\in\Lambda^{2k}\) (and any first-lift contact or external scalar factor separately). Exact Pfaffian cofactor expansion is a bilinear exterior pairing of \(w\) with the complementary Pfaffian tensor of \(S\), up to the original orientation sign. A unitary skew-pair congruence preserves absolute magnitudes and exterior norms; transform source vectors by **the same** congruence into the skew-compatible source coordinates. For a column source \(\lambda^T q\) and \(\lambda=U\chi\) with \(U^T S U=\bigoplus sJ\), the source is \(q'=U^Tq\), not \(U^\dagger q\). The original column projector is \(\bar U P_{\rm can}U^T\), the left singular projector of \(SS^\dagger\); the right projector is generally different. The determinant of \(U\) affects only the oriented phase, not this absolute estimate.

Separate \(r\) low skew pairs from the high pairs and let \(w_j\) be the orthogonal component carrying exactly \(j\) source legs in the \(2r\)-dimensional low subspace. Only even \(j=2a\) contribute to the cofactor: a surviving diagonal skew term removes a collection of **whole** pairs, not separate isolated slots. Let \(e_\ell\) denote the elementary symmetric polynomial of degree \(\ell\), with \(e_0=1\) and out-of-range degrees zero. The complementary cofactor tensor in sector \(j=2a\) has squared Euclidean norm exactly \(e_{r-a}(s_{\rm low}^2)e_{n-r-(k-a)}(s_{\rm high}^2)\), by summing its squared products over distinct whole-pair deletions. Cauchy–Schwarz gives the inverse-free per-term enclosure
\[
 \big|\operatorname{cofactor}(S;w)\big|
 \le \sum_a \|w_{2a}\|
       \sqrt{e_{r-a}(s_{\rm low}^2)
                    e_{n-r-(k-a)}(s_{\rm high}^2)} .
\]
This formula remains valid when high pairs also vanish. When the high product \(\Xi_r=\prod_{j>r}s_j\) is nonzero, and the low pairs are at most \(\varepsilon\), its common-high-factor form is
\[
 \big|\operatorname{cofactor}(S;w)\big|
 \le \Xi_r\sum_a \|w_{2a}\|
  \sqrt{\binom r a}\,\varepsilon^{r-a}
  \sqrt{e_{k-a}(s_{\rm high}^{-2})}.
\]
Thus in a \(2r\)-zero subspace the only possible survivor has \(a=r\); even if \(k\ge r\), its actual source wedge may have no full-low occupation, or small weight there. The even-occupation norms alone do not claim nonzero signed pairing where the tensor orientation makes it vanish. For computation, the raw symmetric-polynomial bound is preferable if a high inverse factor is not separately certified. A near-degenerate cut may need separating/enlarging the actual low cluster or verified subspace interval data; no eigenbasis continuity across crossings is assumed.

For one decomposable ordered wedge with source columns \(q_1,\dots,q_{2k}\), write \(Q\) for an orthonormal basis for their column space, and \(P_{\mathrm{low}}\) for the genuine low source projector. Full rank gives \(\|w\|^2=\det(\langle q_i,q_j\rangle)\); if rank deficient this wedge is zero. Put \(M=Q^\dagger P_{\mathrm{low}}Q\). Then the entire source occupancy profile is given by
\[
 \frac{\|w_j\|^2}{\|w\|^2}=[z^j]\det(I-M+zM).
\]
Indeed applying \(I-P_{\mathrm{low}}+\sqrt z\,P_{\mathrm{low}}\) in exterior degree \(2k\) rescales each orthogonal sector by \(z^{j/2}\), while the Gram determinant of the transformed orthonormal columns is the RHS polynomial. Thus the numerical work is a small Hermitian Gram/projection check on the **actual** source legs, not enumeration over all unrelated principal minors. For sums of source wedges, preserve their original coefficient/contact structure, then bound each independently or sum first with certified cancellations.

## One measurable first physical root invoice

At a frozen actual terminal \(V\), use the positive first-lift reference \(\mu\) of the spectral trim with **both original tagged kernels**. On the named bad slice \(E\subset G^c\), for one true original-label coefficient and each term \(t\) of its exact source/contact expansion, pair the actual scalar/ordered-jet amplitude \(\lvert c_t\rvert\) with the actual source/low overlaps:
\[
 \int_E |c_t|\sum_a \|w^{(t)}_{2a}\|
 \sqrt{e_{r-a}(s_{\rm low}^2)e_{n-r-(k_t-a)}(s_{\rm high}^2)}
 \,d\mu .
\]
This integrates a **nonnegative coefficient-specific energy on the same history**. For a high-product tilt one may compute the equivalent expectation with \(\Xi_r\) retained, not a phase-quenched substitute for the true denominator. Open source weights, ordered derivative/contact rows, complement and restore factors must be bound before forming \(c_t,w^{(t)}\); signs remain in the original signed numerator, not in a separately normalized sector. The corresponding good-row lower enclosure is the actual signed coherent integral less separately certified adverse interaction/source pieces; a norm bound alone is **not** its lower bound. To obtain normalized coefficients use an independent one-sided positive lower for the original denominator. To obtain a W5 rooted norm, require each such invoice with its true original support, admissible jet/Healthy norm, price and branching budget; a finite scalar sample does not suffice.

This identifies a smaller high-value physical dataset than just global low rank: frozen \(V\) and tag/history provenance, oriented first lift and second skew values, one original label's genuine source vertices/retained wedge and contact rows, low/high spectral projector and singular-value enclosures, same-law bad energy above and compatible good signed lower enclosure. The calculation does not infer this data from the existence of #167's exact zero witness or from the unsigned thermal trace. No actual physical instance is available here.

## Exact source-overlap replay

In canonical skew pairs \((\varepsilon,\varepsilon,2,3)\) choose four source legs: one complete low pair, and two orthonormal mixed legs using \(3/5\) of the other low pair plus \(4/5\) of a high pair. The occupancy fractions for 2, 3 and 4 low legs are \(256/625,288/625,81/625\). The odd sector is invisible to the canonical cofactor. At \(\varepsilon=1/144\) the exact unsigned magnitude is \(163/75\), divided by \(\Xi=6\) it is \(163/450\). At exact zero it is \(54/25\). Replacing the two mixed legs by the pure high pair gives zero at exact zero, despite the same source degree \(2k=4=2r\). Replay `python3 hit_joint_source_occupancy.py`. The replay also checks the complex left-versus-right distinction under an exact rational unitary congruence. It checks algebra, not original gauge averages.
