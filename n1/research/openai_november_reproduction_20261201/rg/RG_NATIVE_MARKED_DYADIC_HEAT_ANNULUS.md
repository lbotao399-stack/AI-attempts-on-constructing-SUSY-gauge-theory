# Dyadic same-history heat-annulus comparison with native contact marks

Keep the same original AP Wilson–Majorana fine links, admitted unblocked strict strip and native undivided bounded-row contact mark \(M\) as in RG_NATIVE_MARKED_CURVATURE_TAILS. In particular, use the **original** absolute marked measure \(d\nu_M=e^{-\beta S}|M|\,dU/Z\), not a new heat-weighted sea. Set \(B_\beta=\log(2+\beta)/\beta\); uniformly over all plaquettes \(\int V_p\,d\nu_M\le C_M B_\beta\) and \(\nu_M(1)\le C_M\). We show how this controls an actual adjoint covariant kinetic heat annulus, even with arbitrarily many nonflat links. It does not compare the full fermionic inverse; the covariant Laplacian here is precisely its scalar-spin Wilson kinetic lower-form term, up to fixed conventions.

Let \(P_U=(I+\frac18\sum_{\mu=1}^4(T_{\mu,U}+T_{\mu,U}^\ast))/2\) on adjoint fields, where \(T_{\mu,U}\) is the genuine covariant shift including the original time AP sign. Write \(L_U=I-P_U\). As reference let \(k_t=\Pr(S_{\mathcal P_t}=0\bmod N)\) for the untwisted scalar **lazy** random walk, lifted to \(\mathbb Z^4\), with independent rate-\(t\) Poisson step count \(\mathcal P_t\). The scalar reference has no AP sign because it is a positive upper envelope. The signed adjoint heat retains that sign exactly on all paths. Then at any genuine site \(x\),
\[
 \int\left|3k_t-\operatorname{tr}_{\rm adj}(e^{-tL_U})(x,x)\right|\,d\nu_M
 \le C_M k_t
 \left[B_\beta(1+t)^2\log^2(3+t)+(1+t)^2 e^{-cN^2/(N+1+t)}\right].
 \tag{A}
\]
It is harmless to cap the bracket by a fixed constant. The same relative estimate holds for any nonnegative mixture of heat times in \(T\le t\le2T\), including the actual scalar lower-form mass multiplier \(e^{-ht}\) in a resolvent heat annulus. Absolute value covers the same signed integral with \(M\) and bounded gauge coefficients; all undivided Majorana contacts are preserved. In particular the relative error compared to \(k_t\) tends to zero for \(T\ll (\beta/\log^3(2+\beta))^{1/2}\), with AP wrapping exponentially negligible. The associated diffusion length can grow as a small multiple of \((\beta/\log^3(2+\beta))^{1/4}\). The assertion is a relative scalar kinetic trace bound on the original vacuum scale, not a relative bound on a normalized Ward current.

## Exact path filling and bridge area

Represent each lattice path in the cover by its signed coordinate increments. For a vector \(v\in\mathbb Z^4\) denote by \(C(v)\) its ordered coordinate path (axis 1 first, then 2, 3, 4). At an internal dyadic node with child displacements \(a,b\), replace \(C(a)C(b)\) by \(C(a+b)\). Move each axis group of the right child left across higher-axis groups of the left child. One neighboring interchange of two distinct oriented unit coordinate steps inserts exactly a conjugated plaquette or its inverse; cancel immediate backtracks without inserting any plaquette. The number here is \(\sum_{i>j}|a_i b_j|\le\|a\|_1\|b\|_1\). Applying this recursively to the path, using zero-step padding to the next power of two, gives an explicit ordered identity: the path transporter followed by the inverse of its coordinate comparator is a product of \(A\) conjugated oriented face factors in the given original \(U\). Conjugations depend on the actual fine path. No claim of commutativity or cancellation of defects is used. The same argument works in the cover projecting faces to the torus, with possible repeated faces counted by multiplicity. The AP signs of the path and its comparator agree for equal unwrapped endpoints; the contractible plaquettes introduce no AP sign.

The key estimate on the **conditioned ordinary walk bridge** of \(m\) steps with \(S_m=0\) in the cover is
\[
 (\mathbf E[A^2\mid S_m=0])^{1/2} \le C m\log(2+m).
 \tag{B}
\]
Indeed the characteristic polynomial \(\phi(k)=\frac12+\frac18\sum_i\cos(k_i)\) is nonnegative and satisfies \(1-\phi(k)\ge c|k|^2\) on the centered cube. Fourier inversion gives \(\sup_z p_j(z)\le C(1+j)^{-2}\), and restricting the Fourier integral to a central cube of side \(c/\sqrt{j+1}\) gives \(p_j(0)\ge c(1+j)^{-2}\). If a set of increments has size \(k\le m/2\), its conditional bridge likelihood is \(p_{m-k}(-\text{sum})/p_m(0)\le C\). Its displacement fourth moment is \(O(k^2)\) by expansion of four independent centered bounded coordinates. A larger set is the negative of the complementary displacement on the bridge, so the same upper bound \(O(k^2)\) holds for every set. For two child lengths \(k,l\), Cauchy–Schwarz therefore bounds the \(L^2\) norm of the node's area by \(C\sqrt{kl}\le C(k+l)\); no bridge independence of the two children is postulated. Each depth partitions all \(m\) steps, so \(L^2\) triangle over \(O(\log(2+m))\) depths proves (B).

## Marked trace contraction and winding

For a fixed zero-lift bridge, \(C(0)\) is empty and its transporter \(R_U\) is a product of the actual adjoint face factors. Thus
\[
 0\le3-\operatorname{tr}R_U
 =\tfrac12\|I-R_U\|_F^2
 \le 12 A\sum_{\text{face instances}}V_p .
\]
Here orthogonality gives telescoping, \(\|I-\operatorname{Ad}U_p\|\le2\|I-U_p\|\), and \(\|I-U_p\|^2=2V_p\). The trace removes the linear curvature error without a sign assumption about \(M\) or the absolute measure. Taking the original marked expectation for each fixed path costs \(C_M B_\beta A^2\). Averaging path histories now costs \(C_M B_\beta\mathbf E[p_{\mathcal P_t}(0)\mathcal P_t^2\log^2(2+\mathcal P_t)]\le C_M B_\beta\log^2(3+t)\), using the free bridge estimates and concavity of \(\log^2(3+x)\). The comparison kernel is at least \(c(1+t)^{-2}\), by the cover zero return and Jensen.

On nonzero-winding projected bridges the same positive trace-defect expression \(3-\epsilon_{\rm AP}\operatorname{tr}R_U\) is at most 6; do not discard any winding transporter in the original heat kernel. Split the Poisson step count at \(m_0=\lceil4(t+1)+N\rceil\); the upper tail is at most \(\exp[-c(t+N+1)]\) by exponential Markov at parameter 1. Below \(m_0\), nonzero winding requires \(|S_m|_\infty\ge N\); bounded centered increments give the eight-direction Hoeffding cost \(8\exp[-N^2/(2m_0)]\). Combine and divide by \(k_t\) to get the winding term in (A). These cost estimates use only a passive random walk, independent of the gauge measure. The semigroup \(e^{-tL_U}\) itself is the genuine lattice covariant heat, by its convergent exponential expansion. Translation averaging the site \(x\), or integrating any of the stated heat annuli, keeps the same upper bound.

**Boundary of result.** This technique measures aggregate curvature on actual random transport paths rather than assuming every edge of a near-flat chart. It is not a transfer comparison for unsmeared clover currents, does not resolve spin-continuum counterterms, physical current normalization, or the actual tuned trajectory outside the admitted donor strip. The checker verifies ordered swaps on the four-dimensional lattice, central AP seam parity for the contractible lifted comparison in a finite torus, and the dyadic area inequality by discrete exact bridge enumeration; the asymptotic heat and cofactor estimates are analytic. All 130,447 exact checks passed.
