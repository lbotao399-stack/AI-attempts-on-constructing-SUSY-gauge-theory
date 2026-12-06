# C15 many retained Weyl pairs: a uniform scalar-body pressure criterion

Continue the actual ternary-block and same-Weyl frame of #408, using the full raw singular factor of the 11:42 packet. This controls a quantity left open there: the scalar coefficient of the unintegrated conditional field density after Grassmann Fourier inversion. The number of retained pairs can grow. The remaining pressure hypothesis is stated in the undivided gauge law.

Let \(A_b(\eta)\) be the scalar in the retained field variables (all retained field coordinates set to zero after Fourier inversion). Let \(p\) be the retained pair count, \(s=s_b=(1+1/b)/2\), and normalize \(A_b\) by the scalar of the reference Gaussian, and by the original massless vacuum on the same gauge fiber. Denote \(G(\zeta)=\exp(-s\sum_{j=1}^p\zeta_{2j-1}\zeta_{2j})\). In the ordered Fourier conventions of #408 the normalized scalar extraction on a Wick-stripped tag polynomial \(F\) is
\[
 \mathcal T_s(F)=
 \frac{[\zeta_1\cdots\zeta_{2p}](G F)}
      {[\zeta_1\cdots\zeta_{2p}]G}.
\]
This statement uses a ratio of fixed Gaussian coefficients, not a singular-field partition. At a fixed regular field \(F(0,0)=1\); at a singular field use its corresponding raw \(F\).

For linear tag forms \(a_1,\dots,a_j\), the functional is zero if \(j\) is odd and is the Pfaffian of their compressed Gaussian contraction if \(j=2r\). The contraction is \(s^{-1}\) times the canonical skew form up to the fixed Fourier sign. To verify, adjoin ordered external odd sources, complete the square in the tag integral, and equate coefficients; this also follows by expanding the independent two-coordinate factors of \(G\). Let \(B\) have the vectors of these forms as columns. Compress first to their orthonormal span and factor its Gram volume; on that span the compressed skew matrix has norm at most \(s^{-1}\). Since \(|\mathrm{Pf}|^2=|\det|\), this proves
\[
 |\mathcal T_s(a_1\wedge\cdots\wedge a_{2r})|
 \le s^{-r}\sqrt{\det(B^*B)}.
\]
The complex version uses the transpose for the skew pairing and the conjugate transpose for the volume. For dependent columns both sides vanish. There is no loss depending on \(p\); the bound holds term by term with the actual mixed vectors, not with a Hilbert estimate for an arbitrary exterior polynomial.

Set \(R_s=KS^2/2+LS/\sqrt{s}\) in the 11:12 source notation. Expanding the mixed exponent by ordered sets, each external label can occur at most once; wedging with its tag vector costs its Euclidean norm. The unmarked external quadratic exponent contributes \(\exp(KS^2/2)\). Thus after scalar extraction at a nonsingular field the deviation from the reference scalar is bounded by \(\exp(R_s)-1\) in the original weighted external Grassmann norm. At a singular field of kernel dimension \(h>0\) the bound for the raw scalar is
\[
 |\!|A_{\mathrm{raw},U}|\!|_{w}/|\!|A_{\mathrm{ref}}|\!|
 \le e^{R_s}\, |p_\perp(U)| (bs)^{-h/2}
                 \sqrt{\det(R^*P_{\mathrm{ret}}R)} .
\]
To obtain it, apply the preceding inequality to the radical wedge and each mixed wedge before summing external sets; their joint volume is bounded by the radical volume times the mixed vector norms. The ordinary source rows still use positive physical valence masses; the vacuum stays massless.

Choose the **uncontacted auxiliary filter scale** \(\lambda=(bs)^{-1}\). The full filtered pressure \(P_\lambda\) supplies \(|p_\perp|\lambda^{h/2}\le P_\lambda\) on every singular field, counting two occurrences of each skew-pair singular value. The geometric attenuation \(b^{-h/2}\) of the bare retained means has canceled the entire naive inverse soft-scale cost from saturating the kernel, including the precise reference factor \(s^{-h/2}\). In particular with \(Z_0>0\) on the same gauge fiber and \(\epsilon=(Z_\lambda-Z_0)/Z_0\),
\[
 \|A_b-1\|_w\le e^{R_s}-1+\epsilon e^{R_s},
\]
where \(A_b\) is in normalized scalar units. On the singular part \(P_0=0\), so the auxiliary filtered pressure there is bounded by the *total pressure deficit integral* \(Z_\lambda-Z_0\), since \(P_\lambda\ge P_0\) also on the regular part. If \(e^{R_s}\le9/8\) and \(\epsilon\le1/9\) on this actual fiber, the normalized scalar lies within \(1/4\) of one and its weighted log is bounded by \(\log(4/3)\) by the usual nilpotent algebra series (including its scalar body). An alternative is to verify the direct singular or rank-weighted pressure, which may be much smaller than the complete deficit. Using the 11:42 octave criterion, the simple sufficient margin \(Z_{\rho\lambda}/Z_\lambda\ge \rho+(1-\rho)\,9/10\) implies \(\epsilon\le1/9\). A generic finite pressure ratio is not enough for this numerical smallness.

This supplies a dimension-uniform condition to **invert the scalar** required by the field logarithm. It does not control all nonzero retained-field coefficients in a local analytic norm, prove the physical conditional pressure premise, or add score. A single global annealed estimate cannot replace the conditional bound required here.

## Positivity removes the pressure hypothesis for scalar inversion itself

There is a stronger algebraic result for \(b>1\), when the auxiliary block has nonzero variance \(c_b=(1-1/b)/2\). At zero retained field the inverse transform can be performed on the block noise **first**. On each pair its top coefficient is
\(-c_b(1+b^{-1}\psi_1\psi_2/c_b)\), where the \(\psi_i\) are the ordered fine retained frame means before the dilation. Across the whole orthonormal frame this is exactly the positive chiral terminal
\[
 A_m^{\rm term}=D_m+\tau P,\qquad
  \tau=(bc_b)^{-1},\quad P=P_{\rm ret}.
\]
Here \(P\) is a real same-Weyl frame projector, commuting with \(\gamma_5\) and preserving the charge convention. The harmless factor \(c_b^p\) in the field scalar is restored, and \(m>0\) below is only a regulator of the algebra followed by the finite-field limit \(m\downarrow0\). No physical measure is changed. The sign of the terminal also follows in each pair from the same positive ordered contact of #408, \(c_b+1/b\) rather than \(c_b-1/b\).

For \(0<m\le1/2\), \(D_m\) is accretive and \(\gamma_5\)-Hermitian. On the range of the one-chirality \(P\),
\[
 B_m=P D_m^{-1}P=P(\Re D_m^{-1})P\succeq0 .
\]
Indeed conjugation by \(\gamma_5\) converts \(D_m^{-1}\) to its adjoint and acts as a scalar on this range. The Pfaffian ratio is the **positive** square root of \(\det(I+\tau B_m)\) in the orientation fixed by the original action: it is continuous and nonzero as \(\tau\) increases from zero, and squares to that strictly positive determinant. The original positive-mass Pfaffian itself has the orientation of \(\mathrm{Pf}(C)\), by continuation from \(m=1\) through positive determinants with no zeros. These claims use the original charge-skew action and not a replacement by the modulus at the final step. For invertible \(D\), \(B_0=P\), so at \(m=0\) the unmarked scalar is precisely \(c_b^p(1+\tau)^p p_0=s_b^p p_0\). At singular \(D\) its unmarked scalar is nonnegative by continuity. Therefore in normalized scalar units the conditional zero-source coefficient \(a_0=A_b(0)\) obeys \(a_0\ge1\) wherever the original massless vacuum exists. This is independent of a pressure estimate.

In addition, the normalized **external-source** scalar generating polynomial \(A_b(\eta)/a_0\) has a cutoff- and pair-count-uniform domain. To see it, work temporarily at \(m>0\). The Woodbury inverse contributes the mixed projection term
\[
 -D_m^{-1}P\,\tau(I+\tau B_m)^{-1}P D_m^{-1}.
\]
For the original valence leg multiplier \(F_i=D D_{a\mu_i}^{-1}\) one has
\[
 \|F_i\|\le 2/\sqrt3,\qquad
 \|D_m^{-1}F_i\|\le (2/\sqrt3)(a\mu_i)^{-1}
\]
for \(m,a\mu_i\le1/2\), by the overlap eigenvalue identity in B02 (applied also to \(\|D_m^{-1}D\|\)). These spectral bounds apply in the charge-conjugate contraction on the second leg as well. The two physical quadrature factors contribute \(aM_iM_j\), as in #408. The basic covariance is bounded by \(C M_iM_j/\mu_*\); the projected part is bounded by \(C a\tau M_iM_j/(a^2\mu_*^2)\le C M_iM_j/(\ell\mu_*^2)\) for \(ab\ge\ell,\ b\ge 2\), using \(\|(I+\tau B_m)^{-1}\|\le1\). Importantly no growing rank factor enters this operator estimate. The resulting fixed-field Wick coefficient deviations are dominated by their **own** scalar weight \(\mathrm{Pf}(C A_m^{\rm term})\) times \(e^{K_{\rm term} S^2/2}-1\), where \(K_{\rm term}=C(\mu_*^{-1}+\ell^{-1}\mu_*^{-2})\). Both the undivided moments and their unmarked weight are polynomials in the action entries with valence rows fixed. Pass to \(m=0\) pointwise in those polynomial coefficients, preserving domination and including fields where the terminal Pfaffian vanishes. Integrating on the original conditional gauge fiber then gives
\[
 \left\|A_b/a_0-1\right\|_w\le e^{K_{\rm term}S^2/2}-1.
\]
For a source-independent fiber with \(0<Z_0<\infty\) the finite-field compact lattice yields finite \(a_0\); hence \(1/a_0\le1\) and the source-dependent connected scalar \(\log(A_b/a_0)\) and the absolute inverse \(A_b^{-1}\) are uniformly bounded at a small fixed radius. This estimates the actual scalar extraction relative to its own positive scalar, not a different fermion vacuum inserted into the RG trajectory.

What still requires pressure is a uniform **upper** bound on \(a_0\) (the vacuum-field \(\log a_0\)), plus the remaining unintegrated non-scalar field coefficients and gauge-effective trajectory. This argument does not prove those gates or add credit.

Exact replay for the scalar extraction signs: 9,408 comparisons against an independently expanded ordered Wick Pfaffian, including dependent rows. The terminal argument is a separate operator proof.
A second exact replay verifies 13,552 charge-skew and oriented Pfaffian identities on regular and chiral-singular rational GW blocks with a nondiagonal same-Weyl rank-two terminal.

## Joint finite-direction field/source norm (same retained Weyl space)

The same terminal also controls actual non-scalar dependence when tested in finitely many directions with a bounded total row budget. Before the fine Gaussian integral, the full noise factor is the product
\[
 c_b^p \exp\left[c_b^{-1}\sum_{j=1}^p
 (\chi_{2j-1}-b^{-1/2}\psi_{2j-1})
 (\chi_{2j}-b^{-1/2}\psi_{2j})\right].
\]
In particular it adds the same terminal and keeps the direct field quadratic term as well as its field-to-fine linear terms. For the regulated fixed field write \(A=D_m+\tau P\). The compression and mixed identity are
\[
 PA^{-1}P=B_m(I+\tau B_m)^{-1},
 \qquad PA^{-1}=(I+\tau B_m)^{-1}PD_m^{-1},
\]
where the first equality is on the range of \(P\). The harmless \(C\) factors in Wick contractions are unitary and preserve the frame. The bare-field quadratic kernel after integrating fine fermions is bounded in operator norm by \(c_b^{-1}+b^{-1}c_b^{-2}\tau^{-1}=2/c_b\); this upper bound does not use any sign cancellation of the direct term. The mixed field/valence kernel is at most \(C/(\mu_*\sqrt{\ell})\) in the original physical row units, from \(b^{-1/2}c_b^{-1}\sqrt a D_m^{-1}F_i\); and the external quadratic kernel has the previous \(K_{\rm term}\) bound. All three are dimension-uniform for \(b\ge2\).

Test the actual field by \(\chi=\sum_\alpha \xi_\alpha u_\alpha\) with independent odd \(\xi_\alpha\), retained frame rows \(u_\alpha\), and weights \(v_\alpha\). Write \(T=\sum_\alpha v_\alpha\|u_\alpha\|\). Keep the source radius \(S\) above. Expanding the quadratic generating polynomial at fixed \(m,U\) in the ordered combined Grassmann labels bounds its deviation from its own scalar by
\[
 \exp\!\left(K_{\chi\chi}T^2/2+K_{\chi\eta}TS+K_{\rm term}S^2/2\right)-1 .
\]
The inequality is on the normalized polynomial with both field and external directions present, not a product of separate source marginals. Passing to \(m=0\) in undivided coefficients and integrating on the actual gauge fiber carries the same inequality after normalizing by \(a_0\). For small fixed \(T,S\), the connected polynomial of the tested field and sources (after subtracting the field/source independent \(\log a_0\)) has a cutoff-independent log bound. The radius is for a **total** row budget, not a fixed weight on every independently varying field row at growing volume; we have not obtained an extensive local analytic interaction norm or a bound on \(\log a_0\).
