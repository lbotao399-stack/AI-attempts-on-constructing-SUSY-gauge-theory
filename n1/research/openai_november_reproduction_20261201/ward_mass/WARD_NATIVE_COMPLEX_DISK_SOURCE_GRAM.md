# Joint native source Gram for a common complex-mass Ward disk

Work at a fixed physical cutoff and positive reference bare mass \(b>0\), on the original fine Wilson measure
\[
 d\mu_b(U)=Z_b^{-1}e^{-\beta E(U)}p_b(U)dU.
\]
Use the original one-history **undivided ordered** row tape and the same central complex target mass \(z\) for all cofactor slots. Write \(c_I(z,U)\) for the complementary Pfaffian with source index \(I\) even, including its pinned orientation. Put \(k_I=|I|/2\). The physical gauge/spin/clover sum, ordered signs and conjugate conventions enter the coefficient array \(f_{j,I}(U)\), not the mass weights. The raw mean in \(Z_b\) units is
\[
 m_j(z)=\int \sum_I f_{j,I}(U)c_I(z,U)/p_b(U)\,d\mu_b(U).
\]
The original numerator from two independent copies with the same law is \(m(z)^T Bm(z)\), with the symmetrized original bilinear coefficient matrix \(B=B^T\), **no conjugation of the holomorphic mass**. For the archived heavy convention \(m=(t_1,t_2,w_1,w_2,k_1,k_2)\), the actual orientations are \(P=2(t_2w_1-t_1w_2)\) and \(\widehat\delta=-2(k_1t_2+k_2t_1)\). Audit the map for a different tape; no change in normalizing units or contacts is implicit below.

## One cofactor Hilbert ball produces a joint mean ellipsoid

For an arbitrary positive measurable weight \(s=s(U)\), define \(Q(U)=D_b(U)^\dagger D_b(U)\) and
\[
 C(U)=\frac{\det(Q(U)+s(U) I)^{1/4}}{p_b(U)},\qquad
 g_I(z,U)=\frac{s(U)^{k_I/2}c_I(z,U)}{p_b(U)C(U)},\qquad
 A_{jI}(U)=C(U)s(U)^{-k_I/2} f_{j,I}(U).
\]
The pointwise weighted full-source identity and complex-disk inequality in ward_positive_mass_coefficients yield, simultaneously for \(|z|\le b\),
\[
 \sum_I |g_I(z,U)|^2\ \le 1 .
\]
Using only source coordinates actually present is allowed, by discarding other nonnegative squares. These weights are a Hilbert factorization, **not** a change of reference distribution, field mass, or source. Positive \(b\) ensures its original nonzero \(p_b\); this does not divide by the target Pfaffian, even at complex zeros. Here the source coefficients are mass-independent as displayed. If a row has explicit polynomial mass factors, keep separate monomial coefficient rows and the exact polynomial contraction \(B(z)\); apply the same estimate pointwise or a uniform bound to that contraction, rather than freezing a source coefficient at zero.

Let \(\mathcal H=L^2(\mu_b;\mathbb C^{\{I\}})\), \(Tg=\int A(U)g(U)\,d\mu_b\). The normalized cofactor field has \(\|g(z)\|_{\mathcal H}\le1\); the same \(g(z)\) generates all six complete mean rows. The finite source Gram
\[
 G=TT^\dagger=\int A(U)A(U)^\dagger\,d\mu_b(U)
\]
gives \(m(z)\in\{Lu:\|u\|_2\le1\}\) for any (possibly rectangular, rank-deficient) \(LL^\dagger=G\). Indeed the singular-value factorization of \(T\), or its restriction to the span of the adjointed rows, identifies exactly the image of the Hilbert ball. If only an outward \(G_+\succeq G\) is known, replace it by \(G_+\); support functions \(\sqrt{y^\dagger Gy}\) of these centered complex ellipsoids give inclusion even at zero eigenvalues. This technique needs a certified integrated Gram or an outward bound, not a sample scatter covariance around two backgrounds.

Consequently the complex physical numerator cap can be chosen as
\[
 M_{\rm Gram}=\|L^TBL\|_{\rm op}.
\]
Cauchy–Schwarz gives the upper bound, where operator norm means the largest singular value. It is sharp over the entire justified ellipsoid by Takagi factorization of the complex symmetric matrix \(L^TBL\); this is not a claim that a physical cofactor attains it. In real \(G,B\) conventions it is simply the largest absolute eigenvalue of the real symmetric compressed matrix. For a rational real positive definite Gram bound, the exact verifier for a cap \(M\) is the two rational PSD tests \(M G_+^{-1}\pm B\succeq0\), by congruence. If explicit rational rectangular \(L\) is known, use \(M I\pm L^T B L\succeq0\) without an inverse. Exact zero directions may be preserved rather than artificially padded; for complex factors one can verify the standard Hermitian spectral-norm block matrix \( \left(\begin{smallmatrix}MI&L^T B L\\(L^T B L)^\dagger&MI\end{smallmatrix}\right)\succeq0\).

This cap can be combined by minimum with the older separate decomposable-row bound. That older cap can be better when the weighted full complement norm has large volume cost; no dominance between the techniques is asserted. For a deterministic gauge environment one may optimize \(s(U)\) before the positive-reference Gram is evaluated, keeping the complete source array. For a finite certified bound one may also restrict to the physically used slots, or try a subspace bound on their cofactor vector. Neither fitted covariance nor nearly equal real-mass mean values imply a small complete tape Gram.

## Exact cancellation rather than cancellation between unrelated histories

For \(P\), subtract the same fixed real or complex scalar \(\lambda\) times the full \(t\) vector from the full \(w\) vector, including both components and all contacts. The determinant is unchanged and the new row tape \(w-\lambda t\) can have a much smaller norm than the two naïvely separated mean caps. If carrying \(\widehat\delta\), subtract the common \(t\) direction from its oriented \(c=(-k_1,k_2)\) vector, not from the raw \(k\) coordinates without that sign change. This operation acts **before** averaging each independent history. Replacing the bilinear kernel by its same-history diagonal generally changes the physics and is not used. The complete joint Gram compression already implements every such invertible change covariantly, and accommodates exact dependent rows.

An exact fixture has two complex source coordinates \(\|g\|_2\le1\), \(t=(g_1,g_2)\) and \(w=(g_1+\varepsilon g_2,g_2-\varepsilon g_1)\). Then \(P/2=\varepsilon(g_1^2+g_2^2)\). Separate row caps give \(2\sqrt{1+\varepsilon^2}\), while the exact joint cap is \(|\varepsilon|\), attained on a real unit vector. This is an algebra calibration of the potential gain, not a native source measurement.

With a genuinely certified smaller cap one may rerun the sharp light endpoint Schur screen using the original \(F(0),F'(0)\), not jets of a fitted source. The cap is only a modulus screen; physical linear constraints, ambient signed calibration, B08 heavy sign and score are not established here.

### Source-specific alternative when the full complement norm is too large

For a pure two-gluino tape at fixed \(U\), combine the signed exterior two-forms *before* using the positive-reference bound. A complex two-form \(R\) has skew unitary normal form \(R=\sum_\nu s_\nu e_{2\nu-1}\wedge e_{2\nu}\), \(s_\nu\ge0\), with each wedge normalized. The original decomposable disk estimate and triangle inequality imply
\[
 |I_z(R)|/p_b\le (\sqrt2/b)\sum_\nu s_\nu .
\]
For a chosen common \(\lambda\), apply this directly to the physical forms \(R_j=w_j-\lambda t_j\), not to the separate forms and their triangle sum. If \(u_j=(\sqrt2/b)\int\sum_\nu s_\nu(t_j)\,d\mu_b\) and \(v_j(\lambda)\) are the analogous bounds on the residual forms, one gets
\[
 |P(z)|\le 2[u_2v_1(\lambda)+u_1v_2(\lambda)] .
\]
Any one fixed \(\lambda\) on the disk suffices; do not choose it independently at each gauge field (the independent-history determinant cancellation would fail). This gives a potentially cheaper verified cap even when the full-source Gram norm has poor volume scaling. The same oriented conversion applies to \(\widehat\delta\).
