# Notation of the flagship article

Every section uses these symbols and no others for the same things. Macros are in `preamble.tex`.

## Space-time, spinors, gauge field (knowledge base: Weinberg–Srednicki)

| Symbol | Meaning |
|---|---|
| μ,ν ∈ {0,1,2,3} | directions; 0 is (Euclidean or real) time. Lorentz metric η = diag(-1,1,1,1) |
| a,b ∈ {+,-}; ȧ,ḃ | Weyl indices, ε^{+-} = 1 = -ε_{+-}, raise with v^a = ε^{ab} v_b |
| σ^μ_{aḃ} = (1, σ⃗) (Lorentz), (-i, σ⃗) (Euclid) | Weyl matrices |
| γ^μ (Euclid) | hermitian, {γ^μ,γ^ν} = 2δ^{μν}, γ_5 = diag(1,1,-1,-1) |
| α,β ∈ {1..4} | four-component Majorana column index α = (a, ȧ) (lower undotted a, upper dotted ȧ): λ_α^A = -i(λ_a^A, λ̄^{ȧA})_α, J_{μα} = i(J_{μa}, J̄_μ^{ȧ})_α, Q̂_α = i(Q̂_a, Q̂̄^{ȧ})_α |
| C^{αβ} | charge conjugation, antisymmetric; Cγ^μ symmetric, Cγ_5 antisymmetric; λ̄^α = λ_β C^{βα} |
| A,B,C ∈ {1,2,3} | adjoint colour, structure constants ε^{ABC}, t_A = σ_A/2 |
| ∇_μ = ∂_μ - i A_μ^A ρ(t_A) | covariant derivative; the action carries 1/g² |
| F_{μν}^A | curvature |
| S_cl = (1/g²)∫ (1/4 F^A_{μν}F^A_{μν} + 1/2 λ̄^A γ^μ ∇_μ λ^A) | Euclidean action, weight e^{-S} |
| Q̂_{L,A} = i Q̂_{E,A} | default Noether charge relation from δ_ε S = -∫(∂_μ ε^A) j_A^μ under S_E = -i S_L (contour charges ∮ dz/(2πi) j_z = i Q_E = Q_L already carry Q_L) |
| Q̂_a, Q̂†_ȧ, P̂_μ | Hilbert-space charges; {Q̂_a, Q̂†_ḃ} = -2σ^μ_{aḃ} P̂_μ, P̂^0 = -P̂_0 = Ĥ ≥ 0 |

## Lattice and scales

| Symbol | Meaning |
|---|---|
| s = 0,…,N | levels; s = 0 is the coarsest (reference length a_0), s = N the original lattice. A step goes from s+1 to s |
| a_s | spacing of level s, a_s = L_{s+1} a_{s+1}; L_s odd ratio of the step that ends at s-1 |
| M_{i,t} = a_i/a_t | product of the ratios between levels i ≤ t |
| ℓ | physical period of the torus; n_s = ℓ/a_s sites per side at level s; V_s = n_s⁴ |
| Λ_s = (Z/n_s)⁴ | lattice of level s. All lattice operators are in lattice units |
| U_{x,μ} ∈ SU(2), U_p | link, plaquette. Coarse field at level s: U; next finer field: V |
| Ad U ∈ SO(3) | adjoint matrix |
| W_β(U) = c(U) e^{(β/2)Tr U} | plaquette weight, β = 4/g², c smooth cutoff of positive type |
| T_μ | covariant shift, antiperiodic for the gluino |
| D_W, H = γ_5(D_W - 1) | Wilson operator, its hermitian form |
| D_ov = (1/a)(1 + γ_5 sgn H) | overlap operator; **D = (a/2) D_ov = ½(1 + γ_5 sgn H)** is the dimensionless operator used in all proofs: γ_5D + Dγ_5 = 2Dγ_5D |
| Γ = γ_5(1-D) | lattice chirality; index ν = Tr Γ |
| Pf(CD), 𝒵 | Pfaffian weight, partition function |
| ⟨F⟩_{ℓ,N}, ω_{ℓ,N}(F) | lattice expectation at period ℓ, cutoff N; ω_ℓ, ω its limits N→∞ and ℓ→∞ |
| β_s, g_s² = 4/β_s | coupling of level s; x_s its logarithmic comparison value; t_s = g_s(1+log x_s)^{..} small-field size |
| b_s, S_s, J_s | range of the local terms, large-field threshold, smoothing index |
| E_s, K_s | regular (small-field) and exceptional (large-field) interaction at level s |
| w_s | size of the interaction at level s |
| u_{g,s}, u_{f,s}, z_s | increments of β from gauge field and gluino, wave factor |
| V_w | space of gauge-invariant local polynomials of dimension w; P_w reads the coefficient |

## Continuum

| Symbol | Meaning |
|---|---|
| O(V;f) | renormalized field of the polynomial V smeared with f |
| Θ_{μν} | stress tensor; e vacuum energy density |
| 𝔟_α (𝔅_α) | lattice supersymmetry quantum-master-equation (QME) defect (breaking) |
| 𝖲_{μα} (S), 𝖳_{μα} (T) | the two four-spinor lattice currents ½ F_{ρσ}γ^ργ^σγ_μλ and F_{μν}γ^νλ; J_{μα} = i(J_{μa}, J̄_μ^{ȧ})_α the conserved supercurrent |
| 𝗊_a = i Q̂_{E,a}, 𝗊̄_ȧ | Lorentzian-normalized flux of the supercurrent through a closed surface (Q̂_a[E] = [𝗊_a E]) |
| ensemble A, ensemble P | antiperiodic gluino; periodic with colour seams |
| ℋ, Ω, 𝒟_∞ | Hilbert space, vacuum, common domain |
