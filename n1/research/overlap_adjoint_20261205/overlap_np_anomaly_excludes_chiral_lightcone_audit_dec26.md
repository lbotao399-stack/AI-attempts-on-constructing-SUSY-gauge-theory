# Independent audit: exact current anomaly excludes scalar massless spectral shell

26 December 2026 UTC. Reviewed root note overlap_np_anomaly_excludes_chiral_lightcone_dec26.md, 19:18:21 UTC version. **ACCEPT conditional on inherited same e=0 physical representation and pinned anomaly/current algebra.** No repository, numerical or grade change. The result is a physical spectral statement, not a mass gap theorem or an all-loop coefficient determination.

## Pins and signs

Use exact Algebra Theorem 3 (r,bar r≠0), Theorem 4(32)–(33), blob 5d6e73239bb2937d3225e85794f27910c7446791; Forward cone Theorem 3(28)–(30), d62c681a43badce702f3eccd0bf1cf00f0b3b70a; Generation Thms 3–4, 665ec8161370442f24ec4a74efc49f2925192fb7, all in the same original low-field representation. Algebra and Cone were independently fetched with exact blobs at merged b62ef8e5 during preceding audits. The matching/normalization inputs #949/#953 are as in the parent note. In particular the larger joint hierarchy alone does not give the global physical charge algebra.

The inner product is conjugate-linear in its first variable. For bounded joint spectral Borel set B and ψ in the energy form domain, the adjoint-charge matrix N_ij=<Q_i†Π_Bψ,Q_j†Π_Bψ>=<Π_Bψ,Q_i Q_j†Π_Bψ>. The direct-charge matrix is deliberately M_ij=<Q_jΠ_Bψ,Q_iΠ_Bψ>=<Π_Bψ,Q_j†Q_iΠ_Bψ>. It is the transpose of the usual Gram with direct operators, but is still positive semidefinite. Therefore M+N=a∫_B P(p)dμ_ψ with the same indices as {Q_i,Q_j†}. If Q_iψ=c_iχ, then M_ij=c_i conjugate(c_j)||χ||², i.e. c c†, not its transpose. This point is essential for comparing the range of P on lightlike momenta.

Cone(29) has Q_j†=−∑_{dotβ}S_{j dotβ}bar Q_{dotβ}. Applying the physical local anticommutator {q_i,bar q_{dotβ}}=a∂_{i dotβ} on the smeared scalar state χ, using QΩ=0 and the common operator domain, gives aP_{ij}χ=−a∑_{dotβ}D_{i dotβ} S_{j dotβ}χ. Hence Pχ=−D S^Tχ, equivalently Dχ=−P S^{-T}χ. This fixes the derivative symbol on the spectral support of χ without guessing complex conjugation of the dotted index. Translation-generator signs are consistent with ∂_4B=−[H,B], ∂_kB=−i[P_k,B] in Physical charges (5); t⁴ S^T=I follows by transpose of St⁴=I and symmetry of t⁴. The relation suffices as a vector identity on χ and its spectral measure. S is fixed invertible; s₀=σ_min(S^{-T})>0. In the unitary native convention s₀=1.

With ψ_{β dotβ}=J_{β dotβ β}(h)Ω and χ=barφ(h)Ω, Algebra(33) gives Q_γψ=d_A ε_{γβ}D_{β dotβ}χ with d_A=2ra/3≠0, no sum on β. The ε_{ββ} term vanishes, and any scalar shift is excluded by the derivative identity/vanishing vacuum flux in e=0. Consequently M_ij(B)=|d_A|²∫_B |D_{β dotβ}(p)|² (e_βe_β†)_{ij}dμχ, where e_β is column β of the lower undotted ε. Thus root Eq(3) has exactly the correct orientation. Commutation of the charges with spectral projections follows from Cone Thm3(c), closedness and bounded translation functional calculus. All equalities can first be tested on bounded B and extended using the finite first energy moments. No unbounded operator multiplication outside its domain is needed.

## Massless rank-one exclusion and near-cone control

Take the scalar dominating measure μ_tot=μχ+∑_{β dotβ} μ_{β dotβ}. Positivity of the measure inequality for constant vectors in a countable dense family gives PSD Radon–Nikodym densities almost everywhere, allowing a bounded measurable vector/projection depending on momentum. This eliminates a potential loophole from uncountably many differing massless rays.

At nonzero lightlike p, P=λ₊u₊u₊†, λ₊>0. Some component u_{+,β} is nonzero; the corresponding row β of P S^{-T} is nonzero since S is invertible. Thus there exists dotβ with D_{β dotβ}≠0. But e_β has corresponding β-component zero and is nonzero, so e_β cannot lie in the rank-one range of P. Testing the PSD density against the orthogonal null projection of P forces μχ density zero there. This holds on the whole nonzero cone, independent of choice of ray or spin frame. Since the proof uses all four current components, no particular ray remains exceptional (unlike a one-spinor estimate). Complex conjugate/mirrored identity yields the same for φ. The p=0 atom is deliberately unaffected.

For massive momentum choose measurable orthonormal eigenvectors u_± of P, eigenvalues λ_±=E±|p|. For the two-dimensional alternating ε, its β column is unit with support on the opposite index. Hence |u_-†e_β|²=|u_{+,β}|². Moreover

    Σ_dotβ |D_{β dotβ}|² ≥ s₀² |P_{β,*}|²
      = s₀²(λ₊² |u_{+,β}|² + λ₋² |u_{-,β}|²).

Multiplying by |u_-†e_β|² and summing β gives s₀² times [λ₊²(x²+(1−x)²) + 2λ₋²x(1−x)] with x=|u_{+,+}|². As λ₊≥λ₋, the minimum is (λ₊²+λ₋²)/2 at x=1/2. Thus one can slightly sharpen root Eq(5) to

    (|d_A|²s₀²/2)(λ₊²+λ₋²) dμχ ≤ a λ₋ ∑ dμψ.

Dropping λ₋² gives root (5), valid also at degeneracy and on the light cone. Testing the latter yields vanishing as above. Dividing at λ₋>0 gives ∫ λ₊²/λ₋ dμχ ≤ (2a/(|d_A|²s₀²))Σ||ψ||², and λ₊²/λ₋=λ₊³/(E²−|p|²). For B={E≥ε, m²=E²−|p|²≤δE²}, λ₋/λ₊²=m²/λ₊³≤δ/E≤δ/ε, hence root Eq(7) is correct with the stated linear δ bound. No positivity of a finite-cutoff Ward identity, uniform infrared cutoff removal, or mass gap is used.

## Additional consequence under the already pinned scalar Wightman/rotation theorem

If one invokes Generation Thm3's Lorentz covariance and positive-energy Wightman scalar structure (more than is needed for the matrix proof), the positive scalar norm spectral distribution has the Källén–Lehmann form in the nonvacuum part: a positive measure ρ(ds) on s=m²≥0, times the invariant shell measure d³p/(2E), up to fixed Fourier conventions. This follows by disintegrating the Lorentz-invariant positive energy-momentum measure over timelike shells, with a possible massless shell and translation-invariant p=0 atom treated separately. For positive-time factorized test h(t,x)=η(t)g(x), the vector spectral measure is |Laplace η(E) Fourier g(p)|² times that measure. Choose η≥0, smooth compact in strictly positive time, and g≥0 smooth compact spatial with nonzero integral. Their transforms have a positive lower modulus on E in a bounded interval and on a sufficiently small fixed annulus p₀≤|p|≤p₁ with p₀>0. For 0<s≤s₀ and p in this annulus, λ₊³/s≥(2p₀)³/s and E is bounded, so shell spatial measure in the annulus is bounded below independently of s. The exact weighted moment (6) therefore implies

    ∫_(0,s₀] ρ(ds)/s < ∞,    ρ({0})=0 for the nonvacuum massless shell.

The second assertion follows from (4), since the chosen h samples positive massless-shell measure in the annulus. In particular ρ((0,δ])≤δ∫_(0,δ]ρ(ds)/s=o(δ). This is an inverse-invariant-mass infrared moment bound and finiteness of the infrared piece of the connected scalar zero-momentum susceptibility (∫ρ(ds)/s), after excluding a possible translation-invariant p=0 atom. No UV finiteness, contact-renormalization choice or positive spectral threshold is asserted. A gapless continuum with a sufficiently suppressed low-mass density remains entirely consistent. This extra corollary needs the old Lorentz scalar Källén–Lehmann structure, unlike the central light-cone exclusion, which needed only the joint translation spectrum and physical charge algebra.

No counterexample was found within the pinned hypotheses. An example with massless scalar and nonzero bottom anomaly would have to violate at least one of the four component identities or the physical e=0 charge positivity. Neither a nonzero condensate nor a beyond-perturbative value of r enters the argument.