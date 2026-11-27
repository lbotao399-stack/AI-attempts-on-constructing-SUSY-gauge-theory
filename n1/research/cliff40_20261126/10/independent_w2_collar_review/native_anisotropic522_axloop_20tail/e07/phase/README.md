# True simultaneous AP three-plane source half Gram

Original N6 beta8 zero bare mass, AP physical Gauss transfer. This extends the prior 2D determinant using THREE literal native magnetic components, not three guesses of a response sign or three scalar copies of the same source. Weighted phase preserved for arbitrary complex coefficients.

Fix native upper magnetic spin row r=0 in pinned ward_sample.py (same spin/color row as earlier f). For each spatial plane ξ∈{12,13,23} let f_ξ be the physical one-gluino wavefunction formed from that plane's actual clover field and its gamma bivector row, summed over all spatial source sites. Each based curvature is the four native fundamental plaquette vectors with coefficient1/2. Native gamma row unit norm, and its real scalar products across three planes vanish (checked exact pinned matrices). More generally the three gauge/Fock functions are Hilbert-orthogonal under Haar: distinct plane plaquette leaves have different raw center edge parity, and the sum over Fock sites is orthogonal. Same-plane norm²=216·4·(1/4)·(3/4)=162. Each plane leaf has label n=1 on its four actual spatial links, so K f_ξ=η f_ξ, η=q1^4. Put w_ξ=f_ξ/sqrt162. These are true orthonormal odd, trivial-electric, Gauss physical inputs. The coherent original magnetic source is w_sum=(w_12+w_13+w_23)/sqrt3=f/sqrt486; its true one-slice Rayleigh is m0.

## Uniform source-field nondegeneracy in the true spatial law

Let c be any complex three coefficients and choose ξ with |c_ξ|²≥||c||²/3. For each spatial source site x the plus-plus clover leaf in this plane has a raw outer edge opposite x (take direction a link started at x+b for plane (a,b)). This occurs in exactly one of the four clover leaves on ξ at x, and none of the other two planes' clovers at x. Exact periodic incidence checker verifies all 648 choices. Conditional on all other spatial links, the Fock site-x vector of Σ c_ζ f_ζ therefore varies affinely with that one quaternion, with variable part c_ξ/2 times a three-coordinate orthogonal quaternion projection and one native spin row of norm1. Other plane coefficients can interfere only in the fixed affine term, so cannot remove conditional covariance even for complex phases.

Use actual paired measure π1=v_W F00/S1 with S1=∫v_W F00. Earlier exact native finite-energy proof (8e3d3728 packet) has one-link covariance >C I for any exterior, C=4e−7(3/5)^12, from four original Wilson staples and the true 24-index F00 determinant port. Affine mean squared is thus >3 C |c_ξ|²/4 per site. Sum all 216 actual sites to get E_π1||Σ c_ζ f_ζ||² ≥162 C ||c||²/3. Native 1-particle F block is F00 Y with Y=A_s^-1≥7/85 I (true Wilson pairing/decomposition, no replacement by F00 scalar alone). Therefore on w_ξ the entire native compressed one-slice Hermitian N_3 satisfies
   N_3 ≽ η(7/85) S1 C/3 · I_3.
Also m0≤η(16/3)S1 since Y≤1 and the literal full source obeys ||f(U)||²≤2592 (three real-orthogonal spin rows and clover magnitudes ≤2 per site/plane). Exact ratio gives N_3 ≻ 4e−12 m0 I_3. Moreover the actual coherent sum w_sum has Rayleigh m0 exactly, so λ_max(N_3)≥m0; nothing assumed diagonal about N_3.

## True thermal pairing, determinant and retained response

Half columns h_ξ=X³w_ξ are true common native transfer images, not independently normalized conditional raw responses. Their Gram M_3 has entries <w_ξ,X^6w_ζ>. On unit exterior vector σ=w1∧w2∧w3, scalar Jensen for positive wedge³ X yields
   det M_3 = <σ,(wedge³X)^6σ> ≥ (<σ,wedge³X σ>)^6 = (det N_3)^6
     > (4e−12)^12 m0^18 = 1.6777216e−137 m0^18.
Trace with orthonormal first vector w_sum and two perpendiculars, using scalar spectral Jensen for each, gives
   Tr M_3 > m0^6 [1+2(4e−12)^6] = m0^6 (1+8.192e−69).
These are strict genuine thermal-direction floors, albeit far too weak for a target without matched thermal normalization. They retain off-diagonal phases; a sign-flipped plane changes its cross entries, not its individual norm or determinant. No raw opposite-seam response has been used as a Gram entry.

The physical original G1 connector uses the coherent sum h_sum, not independently marked Γ directions. This packet does not assert original l†Kl dominates the sum of three separate plane connectors; that would be an unjustified dephasing. A normalized determinant would divide by the true Z^3, not m0^18 or a spatial measure, and Z is unmeasured. This physically retained 3D source span is a plane resolution of the original g0; it is not a numerical evaluation of the 649-column thermal frame, its remaining 648 scalar plaquette dressings or any omitted infinite tail. No formal milestone change, sampling, GPU or upload.

Replay python -B -W error check.py, with pinned local native ward source and prior exact one-link covariance reference.
