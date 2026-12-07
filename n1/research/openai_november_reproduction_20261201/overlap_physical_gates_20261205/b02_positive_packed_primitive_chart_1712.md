# B02: positive zero-sum primitive four-form packing on an ultra-thin native chart

The earlier exact coherent pole made the genuine primitive degree-four Gram grow in a positive rank-one spatial direction. Here the **same literal marks**, without replacing their contacts or vacuum normalization, have a positive matrix also on a packed zero-sum subspace after conditioning on a much thinner genuine product-Haar chart. This is a signed native statement in that restricted local law, not ambient RP. The decay in chart probability is not estimated.

## Exact coherent mixed matrix and its quadratic coefficient

Fix a sufficiently small commensurate alternating Cartan angle \(t\), with tuned charged spatial wave \(k_*=-t/2\), and use the actual temporal charged phase \(\exp(i\eta)\) obtained by multiplying the coherent Cartan holonomy with the original AP spin line. Set \(p=\eta/N\) on the lowest folded pair. The neutral line remains AP. At \(\eta=0\) precisely eight complex modes vanish, and at sufficiently small \(\eta\ne0\) the coherent field is invertible. Work first on this coherent angular line. The original two onsite marks are \(F_2(P_{x,+})\) and \(\Theta F_2(P_{y,+})=F_2(P_{y,-}^{\rm ref})\), the coefficient of the same native chiral contact generator as before.

For regular fields, the contact-subtracted chiral block of \(T=D^{-1}\) has zero same-side minus-contact entries and opposite-chirality entries paired by \(T^\dagger=\gamma_5T\gamma_5\). The positive-mass generator, in its massless regular form, gives the \(F_2,F_2\) expectation as the second elementary function of the **three quaternionic squared singulars** of the opposite-chirality cross block \(A(y,x)\). On this coherent Cartan law these are the two charged complex \(2\times2\) squared singulars of \(A_+(y,x)\) and the neutral quaternionic line squared norm \(|A_0(y,x)|^2\). Consequently, with the literal normalized onsite \(F_2\),
\[
 p_0^{-1}\mathcal M(y,x)=
 |\det_\mathbb C A_+(y,x)|^2+
 |A_0(y,x)|^2\,\|A_+(y,x)\|_{\rm HS}^2.                       \tag{1}
\]
This is a positive **entrywise** identity from the true Pfaffian branch of \(\det[I+uvA^\dagger A]^{1/2}\), not an assertion of matrix positivity. The conjugate charged line supplies the Kramers partner for each of the charged complex squared singulars. The neutral line covariance is the time-AP free reference, with its actual Weyl projections. All cross time slices are the literal adjacent \(0,1\) clocks.

By spatial translation covariance write \(d=x-y\). In the charged cross block the only simple pole is the tuned \(k_*,p=0\) mode, and its principal part is
\[
 A_+(d;\eta)=\ell_\eta\,e^{ik_*d_1}B_t+H_\eta(d),
 \qquad \ell_\eta=(Vp)^{-1}=\frac{N}{V\eta},\quad V=N^4 .
\]
The constant \(2\times2\) matrix \(B_t\) is the actual Weyl-to-opposite-Weyl residue at the two clocks. The exact folded alternating formula gives \(D_{\rm soft}'(p)=i\gamma_4/2+O(t^2)\) on the tuned folded soft block. Its hard partner is separated, and the residue on the two physical time slices is the inverse derivative restricted to the temporal constant with the indicated native clock phase. Thus \(B_t=-2i\Gamma+O(t^2)\), with a fixed unitary spin identification \(\Gamma=\gamma_4\) between Weyl slots (the shift sign can flip its overall sign). This is a residue of the actual overlap, not a free replacement of the covariance.

Let \(C_\eta(d)=e^{-ik_*d_1}H_\eta(d)\). Expanding (1) as a polynomial in the signed real \(\ell_\eta\), the quartic coefficient is \(|\det B_t|^2\) independent of \(d\), and the quadratic kernel is exactly
\[
 Q_\eta(d)=
 |\operatorname{tr}(\operatorname{adj}B_t\,C_\eta(d))|^2
 +2\operatorname{Re}\left(\det B_t\;\overline{\det C_\eta(d)}\right)
 +\|B_t\|_{\rm HS}^2\,|A_0(d)|^2.                         \tag{2}
\]
The coefficient is not asserted positive term by term. In particular the second term is retained with its sign. For every zero-sum spatial coefficient vector the entire quartic all-ones contribution vanishes exactly.

## The odd part really cancels on the coherent angular arc

The bare Wilson/collar weight on the commuting coherent line is independent of \(\eta\); changing the common Cartan seam multiplies commuting temporal transports and leaves every plaquette value unchanged. The exact massless vacuum \(p_0(\eta)\) is even. To see this use a spin representation \(\gamma_j=\sigma_1\otimes\sigma_j,\ \gamma_4=\sigma_3\otimes I\). On each fixed spatial Fourier block \((I\otimes\sigma_2)\) times complex conjugation preserves \(i\gamma_j\) and \(\gamma_4\); the time-shift phase is conjugated, while the real sine/cosine layer coefficients and spatial labels in this spin-time matrix remain unchanged. Thus it intertwines the singular spectra of the actual \(D(k;\eta)\) and \(D(k;-\eta)\), with the sign of \(\eta\) appropriate to each charged line; the positive vacuum products coincide. The zero set has no effect on the conclusion for the integrated raw coefficient.

The principal-part remainder satisfies
\[
 \|H_\eta-H_0\|_{\ell^2(\text{slice})\to\ell^2(\text{slice})}
 \le C_t N|\eta| .
\]
For the nonsingular Fourier blocks this follows by the hard \(c_t/N\) floor, a \(C|\eta|/N\) change in the **distributed actual phase** stencil and its uniformly gapped Wilson sign, and the inverse identity. At the tuned \(k_*\) folded low block subtract the exact Laurent residue on both eliminated and retained slots; the remaining finite-dimensional matrix is analytic with bounded derivative in \(p\). This follows from the uniformly nondegenerate soft first derivative and the fixed hard folded gap. The native time-slice Fourier normalization only decreases that bound. Thus the frozen \(H_0\) cubic coefficient integrates to zero on the symmetric angle interval (odd \(\ell_\eta^3\), even real \(p_0\)). The true residual cubic kernel has small operator norm relative to the \(\int p_0\ell^2\) scale: it is linear in \(H_\eta-H_0\) with constant coefficients and conjugate terms, so after removing the scalar weights its relative bound is
\[
 |\ell_\eta|\, C_tN|\eta|=C_t N^2/V=o(1).
\]
Multiplication by the spatial phases is unitary modulation and does not insert a packing cardinality. No uncontrolled cubic term is discarded by absolute value before making this parity reduction.

## Positive packing gap at the quadratic order

Uniformly for the old small coherent \(t\), the hard cross kernels \(H_0\) and \(A_0\) have bounded spatial row/column \(\ell^2\) norms. Moreover, as \(N\to\infty\) and then small commensurate \(t\to0\), they converge in those norms to the native trivial infinite-volume Weyl cross kernel \(H_{\rm f}\). Here the order of statements is limsup in the compatible \(N\) sequence for fixed \(t\), followed by \(t\to0\), so one may choose a fixed sufficiently small commensurate angle and then take large cutoffs.

A direct Fourier justification uses the previous folded free-relative estimate for all three spatial coordinates. Away from a fixed small spatial neighborhood of the tuned origin, the native coherent block singulars are uniformly bounded below and the time Fourier sums tend to their integrals, with finite-limit convergence to the trivial symbol as \(t\to0\). Near that spatial neighborhood the same free-relative estimate bounds the folded inverse by
\(C/\sqrt{|k-k_*|^2+p^2}\); away from the small momentum origin the Brillouin compactness and \(O(t)\) Wilson-sign comparison supply the uniform hard gap. Removing the one exact soft carrier and treating the bounded Laurent regular part there separately, the temporal average is bounded by
\[
 C\{1+\log[1/(|k-k_*|+N^{-1})]\}.
\]
The same bound holds for the free neutral block with its AP momenta and center zero. Its squared contribution in spatial neighborhoods of radius \(\delta\) tends uniformly to zero as \(\delta\downarrow0\), since the spatial dimension is three and the discrete point \(k_*\) carries \(O(N^{-3}\log^2N)\). This yields strong spatial \(\ell^2\) convergence by Parseval, finite-position convergence and convergence of norm; the nearest-offset embedding in the spatial torus is used. The modulation \(e^{-ik_*d_1}\) tends to one on every fixed position and preserves \(\ell^2\) norms, so it does not change the limiting comparison. At finite small \(\eta\), the preceding slice operator bound gives the same uniform short-arc row/column \(\ell^2\) bound and convergence.

Hence the kernel (2) converges in spatial \(\ell^1\) to its trivial reference \(Q_{\rm f}\), by the elementary product \(\ell^2\times\ell^2\to\ell^1\) bound. This also bounds all other polynomial coefficients of order at most two and the first and zeroth coefficients uniformly in \(\ell^1\) (the latter involve third and fourth powers of the same bounded kernels). At \(d=0\) the native trivial opposite-chirality clock kernel is \(H_{\rm f}(0)=h\Gamma\) with real \(h\ne0\), and \(|A_0(0)|^2=h^2\): spatial sine terms cancel by spatial parity and the actual temporal nearest-slice numerator is nonzero, as in the previous free RP calculation. With \(B_{\rm f}=-ib\Gamma,\ b=2\), the terms of (2) at zero are respectively \(4b^2h^2,-2b^2h^2,2b^2h^2\). Thus \(Q_{\rm f}(0)=4b^2h^2>0\). The negative determinant-interference piece is included in obtaining this positive margin.

Choose fixed spatial packing distance so that the \(\ell^1\) tail of \(Q_{\rm f}\) outside that distance is less than one quarter of the diagonal. Then small fixed \(t\) and sufficiently fine \(N\) preserve a positive lower bound on the Hermitian part of this quadratic coefficient on **all** such packed coefficient vectors, by absolute off-diagonal row/column Schur norms. This argument only needs a packing (one can use a cube of side at most \(N/4\)), and is not a claim of positivity of every exact Fourier eigenvalue of the unpacked quadratic kernel. Using the signed-average cubic estimate above, the true coherent angular integral is positive on packed zero-sum vectors on a sufficiently small symmetric arc. Indeed \(\inf|\ell_\eta|\) on \(|\eta|\le r\asymp N^{-9}\) grows like \(N^6\), so the lower-degree terms are negligible relative to the quadratic term; the \(Q_\eta-Q_0\) variation is controlled in Schur norm by the uniform row/column \(\ell^2\) bound and \(C_tN|\eta|\). The scalar quadratic integral has size
\[
 \int_{-r}^{r} w_\beta p_0(\eta) \ell_\eta^2\,d\eta
 \asymp_t w_\beta(*)p_{\rm red}\, r\, a^2 V^{-2},\qquad a=r/N.
\]
The hard product comparison and the native eight-slot detuning estimate justify both sides. All cancellations were done in the raw Pfaffian integral, not by dropping the massless vacuum denominator.

## Transfer to a genuine very thin transverse Haar chart

Keep the original seam Haar disintegration and the same collective angle arc. Let **all** transverse coordinates vary on actual product-Haar local balls of max radius \(b_N=N^{-30}\) about the coherent values. This is a positive-volume full-dimensional chart, not a Cartan or translation-dependent conditioning surface. Strict positive collar and Wilson gap persist. In the distributed relative frame, each such configuration differs in stencil/overlap norm by \(O_t(b_N)\) from the coherent field at the same angle. Apply the earlier raw Grassmann completion with fixed eight-space: actual hard inverse is \(O_t(N)\), actual soft matrix \(O_t(a)\), local soft legs \(O(V^{-1/2})\). Perturbing to this genuine transverse history changes the hard log Pf ratio by \(O_t(V N b_N)\), the hard inverse by \(O_t(N^2b_N)\), each dressed low leg by \(O_t(Nb_N)\) and the soft Schur by \(O_t(b_N)\). From every fixed-degree completed minor (and all deterministic contact terms), the **per-entry** raw difference is at most
\[
 C_t p_{\rm red} V^{-4} N^5 b_N .
\]
For the four-soft-pair term the hard Pf ratio and soft-leg change have the displayed bound. For each \(j<4\) soft-pair term use the earlier factor \((aNV)^{4-j}\); differentiating one soft Pf factor gives \(N V b_N\) times a remaining power of \(a N V\). Differentiating a hard leg or low leg is smaller. The actual gauge weight ratio at a fixed angle differs from its coherent value by \(O_t((1+\beta)Vb_N)\), smaller than this bound in the running logarithmic range. This coordinate estimate treats the raw source directly and needs no inverse of the possibly singular standard high block.

Over at most \(N^3\) packed sites, a Schur bound by the maximum entry times the number of sites gives transverse error relative to the preceding positive raw quadratic operator margin at most \(C_tN^{20}b_N=o(1)\), uniformly in **each** allowed transverse coordinate. Integration on this true product-Haar chart with the actual massless Pfaffian normalization is therefore positive on every packed zero-sum smearing. If an intrinsically Hermitian conditional expectation is required, take the disjoint equal physical mixture of the chart and its exact reflected chart; the same estimate applies to the Hermitian part (or by conjugate symmetry) with the literal original reflection. The conditional normalization is \(\asymp_t w_\beta(*)p_{\rm red}r a^4\) times the transverse chart's Haar volume, by the earlier fourth-derivative normalization, so the signed lower metric in the zero-sum packed subspace is of order \((Va)^{-2}\) times the squared coefficient norm.

This is a new **signed conditional packing** after exact rank-one removal by the probing subspace, not by modifying any individual primitive mark. It does not prove positivity on every spatial lattice vector, or positivity on the full ambient law. The transverse chart is intentionally thin; its probability in the unrestricted Gibbs measure is not controlled. No physical score change follows.

## The full fixed-spacing packed degree-four block, not only zero-sum

The foregoing estimates actually also control the constant spatial direction without dropping the leading term. On the coherent angular line the full integrated Gram is a **positive** quartic all-ones matrix, plus the quadratic operator proved to have a uniformly positive lower bound on all the packed vectors, plus the operator-small signed cubic remainder and lower terms. The transverse perturbation estimate is small relative to that quadratic lower bound on the whole packed space, not merely its zero-sum subspace. Thus the entire fixed-spacing packed primitive degree-four block on the reflection-symmetrized ultra-thin native chart has a strict lower of order (Va)^−2, and its zero-sum restriction does also. The constant observable 1 is exactly orthogonal to this charged four-form block on the index-zero chart by the actual axial selection rule. This remains restricted to the same chart and mark degree; no joint native gate across all gauge or fermion functions is inferred.

For the explicit nonzero real h used above, the free symbol is D⁻¹=I−iγ·sin q/(h_W(q)+a_W(q)). At zero spatial offset and one-unit time separation, the contact drops and the odd spatial terms integrate to zero. The γ₄ coefficient, up to the convention for forward time Fourier sign, is the strictly positive integral of sin²(p)/(h_W+a_W) over the Brillouin box. The apparent origin singularity is integrable and the integrand is nonzero on an open set. Thus the diagonal quadratic margin uses an actual clock integral, not an assumed free positivity sign.

See the [thicker crossover chart](b02_thickened_packed_chart_and_probability_1712.md) for the sharpened radius and original-law rarity estimate.