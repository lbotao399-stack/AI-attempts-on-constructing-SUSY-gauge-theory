# Extensive later-pivot near-null sectors are negligible for fixed-order terminal sources

Work at a fixed actual canonical width \(b\) independent of \(N\), native AP, \(\beta=4\log N\), original Wilson/collar Haar, literal pivot \(A_b=D+\alpha_b P_b\), and positive body \(p_A=|\operatorname{Pf}(C A_b)|\). Use the genuine normalized terminal partition \(Z_A=\int e^{-\beta S}w p_A\). This is not the vacuum \(Z_0\) or a signed Ward denominator. The statement applies on the very positive-support near-singular neighborhoods of the folded construction; no change of weights is made.

## Lower anchor at a genuine positive-width pivot

For fixed \(b\) the existing [near-flat positive-width gap](OVERLAP_B085_POSITIVE_WIDTH_HIGH_SHELL.md) gives \(\|A_b^{-1}\|\le C_b\) on the actual flat-centered link cap \(\|U_e-I\|\le c_b\). Restrict the denominator to independent genuine Haar link balls of radius \(\delta=t\beta^{-1/2}\), which are inside that cap for all sufficiently large N at fixed b. There are \(4V\) links, each with Haar probability at least \(c\beta^{-3/2}\); the neighborhood is inside the strict collar, each local collar factor has a fixed positive lower bound, and \(\beta S=O(V)\). The magnitude formula and \(12V\) fine complex components give \(p_A\ge C_b^{-6V}\). Thus
\[
 Z_A\ge\exp[-6V\log\beta-C_b' V].
\]
No such argument is offered uniformly in a growing b, or for a signed cancellation denominator.

## Fixed orders of *complete* terminal sources

Let \(J=CA_b\) be the actual skew matrix of dimension \(2L=12V\). Its unitary skew normal form consists of \(L\) blocks \(\lambda_j\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\) with \(\lambda_j\) the pair singular values of \(A_b\), because C is unitary. For any \(2r\) linear Grassmann insertions, at fixed \(r\), the coefficient in the original Gaussian is an exact complementary exterior pairing. In norm it is bounded by the norm of the wedge of insertion rows times
\[
 \left(\sum_{|I|=L-r}\prod_{j\in I}\lambda_j^2\right)^{1/2}.
\]
To see this, expand the exponential in the skew normal form and use Cauchy–Schwarz in the canonical monomial basis. Congruence determinant is unit modulus; no inverse \(A_b^{-1}\) appears. It also bounds a general bounded-norm \(2r\)-form insertion, including any finite sum of fixed-degree complete gauge-source contacts, with its actual coefficient norm. Direct source contacts of smaller degree have the corresponding bound at that degree. For fixed-order marks with polynomial coefficient norms (as with finite AP paths, gapped overlap derivatives and polynomially weighted source sums), their sum costs only \(N^{C_r}\): \(\binom{L}{r}^{1/2}\) is polynomial, not exponential. Check degree and coefficient norm in the actual complete source before applying the estimate.

Suppose a gauge-measurable event has at least \(\eta V\) complex **singular slots** below \(\varepsilon<1\), for fixed \(\eta>0\) and \(12V\) slots. It has at least \(\eta V/2\) skew pairs that small. In a degree-\(2r\) Gaussian coefficient at most r such pairs can be removed. Since \(\|A_b\|\le1+\alpha_b\), for their original weighted absolute contribution
\[
 {1\over Z_A}\int_E e^{-\beta S}w\,|\mathrm{cofactor}_{2r}(U)|\,dU
 \le N^{C_r}\exp(6V\log\beta+C_b'' V)\,
    \varepsilon^{\eta V/2-r}.
\]
The normalized product Haar measure and normalized literal collar (or its fixed per-face supremum absorbed in \(C_b''\)) are used here. At \(\varepsilon=N^{-M}\) for any fixed M>0, this decays as \(\exp[-cV\log N]\) for all large N. Even \(\varepsilon=\beta^{-M}\) gives exponential decay at the \(V\log\beta\) scale if \(M\eta/2>6\). The same bound for r=0 controls the body's event weight. This is independent of how small or irregular the unweighted Haar neighborhood might be.

Consequently extensive ultra-small singular subspaces on deterministic later-width fixtures are harmless for this class of **finite unnormalized Gaussian coefficients after positive-body normalization**. The relation does not bound a few isolated soft slots, a quotient by an unknown original signed reader, or \(Z_A/Z_0\). A genuine source-relative comparison and typical subextensive soft-pole control remain the harder problem.

## Exact retained-source analyticity without an exceptional set

For a finite-rank projection \(\Pi\le P_b\) compatible with charge, consider a complex finite matrix mark \(M=\Pi M\Pi\) such that \(CM\) is skew. If \(A_b\) is invertible, for \(y\in{\rm Ran}(P_b)\) set \(u=A_b^{-1}y\). The real-part inequality \(\alpha_b\|P_b u\|^2\le \Re\langle u,y\rangle\le\|P_bu\|\|y\|\) proves \(\|P_b A_b^{-1}P_b\|\le1/\alpha_b\), despite the unbounded unmarked inverse. Exact determinant/Pf squaring then yields
\[
 \left|\operatorname{Pf}(C(A_b+M))\right|
 \le p_A\, (1+\|M\|/\alpha_b)^{\operatorname{rank}(\Pi)/2}.
\]
This also holds at singular \(A_b\): its kernel lies in \(\ker P_b\), so the finite mark M kills that kernel, and both Pfaffians are zero. Multivariable Cauchy gives original-law normalized analytic bounds on every coefficient of such retained finite-rank marks; division by a pointwise zero Pf is not needed to integrate. These include genuinely retained marks but not arbitrary microscopic changes in D or in \(P_b\).

For a source with eliminated legs one may instead use a real positive rank load \(A_\lambda=A_b+\lambda\Pi\) with the appropriate charge symmetry. Where this loaded pivot is invertible its compressed inverse is bounded by \(\lambda^{-1}\) by the same argument. The determinant ratio relative to \(\operatorname{Pf}(C A_\lambda)\), with perturbation \(M-\lambda\Pi\), then gives the bound above with factor \((2+\|M\|/\lambda)^{\operatorname{rank}(\Pi)/2}\). If \(A_\lambda\) is singular, its kernel is in both \(\ker P_b\) and \(\ker\Pi\), and both its Pf and the marked Pf are again zero. The resulting coefficients are controlled by the *loaded* positive law; without a quantitative partition ratio or other source-relative estimate that is not an original-law bound. No claim that microscopic marked coefficients all lie in the retained range.
