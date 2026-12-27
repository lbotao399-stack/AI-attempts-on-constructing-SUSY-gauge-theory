# Explicit same-chirality improvement surface suppression on the ordinary local vacuum sector

26 December 2026 UTC. Read-only independent derivation. Sources: Algebra 5d6e73239bb2937d3225e85794f27910c7446791 Theorem 1(15) and §1; old charge-limit theorem 1674ccac109997ba31e4f3eac881633488875086 Theorem 2, (14),(15); old Locality 82b280a78353f3609c0a2977cbd866b9208d911b Theorem 1(a–d), (2),(3); Rotations 85f13a2f3805d247d5966581607b14f31523f1a6 Theorem 3; Forward cone d62c681a43badce702f3eccd0bf1cf00f0b3b70a Theorem 3; Norm charges #902 1e98715c10fbfb5ad50f63ccba0405e9e37b9994, §§1–4, especially (1),(6),(8)–(13). All use their pinned selected ordinary massless all-axis AP trivial-center vacuum representation and e=0. For full all-dimensional local Hilbert transport use #958 Generation 702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1 Corollary 2, not local high-field operator closure. No claim about measured Wilson lines, walls, strings, external-center sectors, or all reference couplings.

## 1. Exact current contact, not inferred from an already vanishing anticommutator

Algebra Theorem 1 explicitly takes the full same-chirality local current variation C_{μ;αβ}=q_β J_{μα}. Its antisymmetric part in αβ is zero (conserved gradient of charged scalar excluded by free nonnull amplitude). Its symmetric part has exactly the improvement
\[
 C_{\mu;\alpha\beta}=M_{\mu\nu;\alpha\beta}\partial_\nu B',
 \quad M_{\mu\nu;\alpha\beta}=c[\gamma_\mu,\gamma_\nu]C^{-1}|_{\alpha\beta},
 \quad M_{\mu\nu}=-M_{\nu\mu},
\]
with B' a fixed linear combination of charged scalar bilinears U (the coefficient c may be absorbed in B'). The non-improvement conserved component is eliminated by the scalar flux test in the proof. The conjugate chirality has the corresponding barred improvement. Thus no field component of the actual gauge-invariant same-chiral current contact is simply dropped. M_{44}=0, so time component contains **only spatial derivatives**. This identity is between the old separated local field classes, and is converted to the real-time selected fields by the proof of charge-limits Theorem 2(b): its (15) matrix element analytic continuation applies whenever the variation of O in the low multiplet is a low field or derivative thereof. For O=J_{4α}, q_β O is exactly the derivative of this low charged scalar. That is one of the cases covered by the proof, even though the list of equations labeling the multiplet table in the statement does not repeat Theorem 1's same-chiral improvement. Spatial ∂k incurs no time Wick factor.

Use exactly the normalized complex time filters η_R of #902(6), with support in fixed [-τ,τ], b=p log R, E0=R^-p, p≥2 (p is filter exponent, not spatial momentum). Let χ_R(x)=χ(x/R), χ=1 on unit ball, compact supported. With the native Q (rescaling by physical sqrt(2/a) multiplies constants only), on D_loc of #902 Lemma 1,
\[
 \{Q_\beta,Q_\alpha^R\}
 =\sum_j M_{4j;\alpha\beta}(\partial_j B')(\eta_R\otimes\chi_R)
 =-\sum_j M_{4j;\alpha\beta} B'(\eta_R\otimes\partial_j\chi_R)
 =:\mathcal S^R_{\alpha\beta}.
\]
All products defined on D_loc and D∞ by actual low-field energy bounds. This is exact for every R, not an inference from the global algebra or a formal unrenormalized tensor. The reflected chirality uses its own separately localized barred current with the SAME η_R, not the actual Hilbert adjoint of Q^R (which uses conjugate η_R and can diverge).

## 2. Scalar vacuum spectral representation and bound without mass gap

By Locality Theorem 1, B' is a Lorentz scalar tempered field, with positive vacuum spectral measure for its adjoint pair and support on the closed forward cone. The standard scalar spectral disintegration, from unitary proper Lorentz invariance of the measure, is a measure at zero momentum plus a positive mass-squared measure dρ(m²) times d³k/(2E), E=(m²+|k|²)^1/2, on nonzero future momenta. One may absorb Fourier constants into ρ. This includes a massless shell atom and arbitrarily soft continuous spectrum. A possible zero-momentum atom (including nonzero condensate or invariant vectors) is annihilated exactly by the derivative test in the surface operator. No vacuum expectation needs to be subtracted from B'.

For completeness, ρ([0,M²]) grows at most polynomially and is finite near zero: take a fixed spatial test u with |û| bounded below on a small annulus 0<c_1≤|k|≤c_2, a smooth fixed η with |η̂|≥1/2 on [0,2], and η_ℓ(t)=ℓ η(ℓt). The energy-bound estimate of charge-limits Theorem 2(a) on vacuum gives ||B'(η_ℓ⊗u)Ω||²≤Cℓ^N for ℓ≥1. Restricting the positive spectral integral to m≤ℓ and the fixed annulus, E≤2ℓ for large ℓ and 1/(2E)≥1/(4ℓ), so it is ≥cℓ^-1ρ([0,ℓ²]). Thus polynomial mass growth. This argument uses positivity and old fixed-profile energy bounds only.

For a single component, by Cauchy over finite constants M, write a uniform bound
\[
 \|(1+H)^r\mathcal S^R_{\alpha\beta}\Omega\|^2
 \le C R^6\int d\rho(m^2)
 \int\frac{d^3k}{2E}\,|k|^2|\widehat\chi(Rk)|^2
       (1+E)^{2r}|\widehat\eta_R(E)|^2 .
\]
At massless p=0 the integrand understood in the measure sense, locally integrable in three spatial dimensions. Split E≥E0 and E≤E0.

**High**: use k'=Rk, 1/E≤R/|k'|, |η̂_R(E)|≤2e^-b |ĝ(E)|, E≥m, and ĝ rapidly decreasing (#902 Lemma 2). For each r choose N beating the mass-measure growth so (1+E)^{2r}|ĝ(E)|²≤C_r(1+m)^-N. The spatial integral becomes bounded by a constant times R²∫|k'| |χ̂(k')|² d³k'; the apparent singularity at k'=0 is canceled by derivative factor. Hence high contribution ≤C_r R² e^-2b=C_r R^{2−2p}.

**Low**: E≤E0 implies m≤E0, |k|≤E0. Bound η̂,χ̂,(1+E)^{2r} by constants and 1/E≤1/|k|. Then
\[
  \int_{|k|\le E0}|k|^2/(2E)d^3k\le C E0^4.
\]
The low contribution ≤C_r R⁶ρ([0,1])E0⁴=C_r R^{6−4p}≤C_r R^{2−2p}, since p≥2. This is the massless worst-case phase-space estimate; no absence of massless atom or mass gap assumed. Consequently
\[
 \boxed{\ \|(1+H)^r\mathcal S^R_{\alpha\beta}\Omega\|
 \le C_r R^{1-p}\to0.\ }
\]
Barred tensor has same bound with its own positive scalar measure, regardless of whether the two measures agree.

## 3. All local states on the established real-time D_loc (not arbitrary high fields)

For A in selected P_loc choose a bounded localization radius ρ_0 with each compact factor supported in |t|+|x|≤ρ_0. Derivatives of χ_R have support |x|≥R, and η_R support |t|≤τ (actual functions become large at negative energy but support stays fixed). For R>ρ_0+τ the shell insertion is spacelike to every factor of A: spatial separation ≥R−|x_A| >τ+|t_A| ≥|t_shell−t_A|. B' is even, so exact graded locality Locality Theorem 1(c),(3) gives
\[
 \mathcal S^R_{\alpha\beta}A\Omega=A\mathcal S^R_{\alpha\beta}\Omega.
\]
Use actual fixed-A polynomial energy graph bound ||(1+H)^r AΨ||≤C_{A,r}||(1+H)^{r'}Ψ|| from charge-limits Theorem 2(a) and finite products. Thus
\[
 \boxed{\ \|(1+H)^r\{Q_\beta,Q_\alpha^R\}A\Omega\|
 \le C_{A,r}R^{1-p}\to0,\quad A\Omega\in D_{loc}.\ }
\]
Independent of allowed fixed plateau shape, fixed finite τ and additional normalized compact time convolution (Fourier bounded factor, enlarged finite spacelike margin). This uses actual shell locality, not an exchange of limit with unbounded A without graph estimate. It also applies in the selected extremal component under the locality/energy/spectral assumptions of #902 Theorem4. By #958 unitary transfer the result acts on a **dense domain in the full all-dimensional local-word Hilbert space**; the real-time local operations are the old selected ones. Do not extend this quantitative rate to arbitrary high smeared Euclidean words without a new real-time locality/energy supplier.

## 4. F09 interpretation

The existing global same-chirality zero on D(H) and the #902 distinct-radii anticommutator limits give the operator relations on selected D_loc; the new statement additionally identifies and suppresses the actual local derivative improvement *before* using the global algebra. Gauge transformation terms act trivially on the physical singlets: finite-cutoff operators, marks and renormalization maps are gauge invariant, so differentiating their exact gauge covariance gives zero infinitesimal gauge variation on each singlet word; descend through the physical null quotient and local dense algebra. This is a statement about gauge transformations on the gauge-invariant Hilbert representation, not construction of unbounded gauge generators on elementary fields. No extension to sectors with center twists, external lines, walls or strings is claimed. The stated boundary conditions are the periodic gauge, trivial-center vacuum history and ordinary sector generated by compact local fields; the explicit surface estimate proves the improvement vanishes there in the same permitted complex-filter class as F02/F03. The estimate is on all selected local states, not just vacuum. It gives concrete support for unchanged F09 clause2 for that ordinary sector, subject to the independent gauge-invariance and exact same-chirality contact assumptions just stated. A grade decision also must check the declared physical sector and remaining F05/F06/E13/E16 scopes; no score or repository edit here.
