# Dictionary: the target theorem in Lean and in physics

The theorem is `Paper.SuperYangMills` in
[`Target.lean`](../formal/overlay/Paper/Target.lean). It uses the 60 definitions
below and Mathlib, nothing else. `formal/receipt.py` checks that this list is
complete. The tests are in
[`TargetTests.lean`](../formal/overlay/Paper/TargetTests.lean).

Indices 0, 1, 2 are space and index 3 is time. The Minkowski metric is (+,−,−,−)
with the plus sign at index 3. All names below have the prefix `Paper.`

## Lattice

| Lean | Physics |
|---|---|
| `SU2` | the gauge group SU(2) |
| `pauli` | σ₁, σ₂, σ₃ |
| `adjoint` | Ad(g)ₐᵦ = ½ tr(σₐ g σᵦ g⁻¹) |
| `Lattice` | the periodic lattice (ℤ/N)⁴ |
| `unitStep` | the unit vector μ̂ |
| `GaugeField` | link variables U_μ(x) |
| `plaquette` | U_{μν}(x), the product of links around a plaquette |
| `fineSite` | the embedding of the gluino lattice (N sites) in the gauge lattice (2N sites) |
| `fermionLinks` | V_μ(x) = U_μ(x) U_μ(x+μ̂), the links on which the gluino moves |
| `haar`, `gaugeMeasure` | Haar measure on SU(2), and ∏ dU_μ(x) |
| `IsCutoff` | a smooth class function c(U_p) ≥ 0 that vanishes unless ‖U_p − 1‖ ≤ 1/1000 |
| `wilsonWeight` | ∏ₚ exp(β/2 · tr U_p) c(U_p), β = 4/g² |
| `gamma`, `gammaFive` | Euclidean Dirac matrices in the chiral basis |
| `chargeConj` | the charge conjugation matrix C |
| `Component` | the indices (site, spin, color) of the gluino |
| `FieldOp`, `onSpin` | matrices on these indices, and a spin matrix acting at every site |
| `hopping` | covariant forward shift, with a sign at the boundary |
| `wilson`, `hermitianWilson` | the Wilson operator with mass −1, and H = γ₅ D_W |
| `overlap` | Neuberger's operator D = ½ (1 + γ₅ sign H) |
| `Grassmann`, `gluino` | the Grassmann algebra and its generators λ |
| `berezin` | ∫ dλ |
| `gaussian` | exp(½ λᵀ M λ) |
| `latticeIntegral` | ∫ dU dλ weight(U) exp(½ λᵀ C D λ) F(U, λ), massless |
| `expectation` | ⟨F⟩ = ∫ F / ∫ 1 |

## Local fields

| Lean | Physics |
|---|---|
| `Field` | labels of tr λλ, tr λ̄λ̄ and tr F_{ρσ} λ_α |
| `Field.fermionic` | whether a field is fermionic |
| `fieldStrength` | F^a_{ρσ}, read off from one plaquette |
| `latticeField` | the lattice fields λᵀ C P_± λ − 6 and F^a_{ρσ} λ^a_α |
| `Space`, `position` | ℝ⁴, and the point a·x of a lattice site x |
| `latticeCorrelation` | a^{4k} Σ f(ax) ⟨(Zφ)(x₁) … (Zφ)(x_k)⟩ |
| `timeFactor` | F_{4k} = −i F_{0k} between Euclidean and Minkowski components |

## Minkowski space and quantum theory

| Lean | Physics |
|---|---|
| `metric`, `lorentzForm` | η and x·y |
| `sigma` | σ^μ, with the identity as time component |
| `diracGamma` | Minkowski Dirac matrices γ^μ |
| `lorentz` | the Lorentz matrix Λ(A) of A ∈ SL(2,ℂ) |
| `spinor` | the action of A on four-component spinors |
| `covariance` | the finite-dimensional representation in U(A) φ(x) U(A)⁻¹ |
| `conjugation` | φ* in terms of φ; the Majorana condition |
| `QuantumTheory` | Hilbert space, vacuum, domain, fields, Poincaré representation, Wightman functions |
| `QuantumTheory.momentum` | P_μ |
| `QuantumTheory.word` | φ₁(f₁) … φ_k(f_k) ψ |
| `tube` | the domain where the Wightman functions are analytic |
| `shifted` | real points moved slightly into the tube |
| `IsWightman` | the Wightman axioms with a unique vacuum |
| `euclidean` | the point (−iτ, x) |
| `QuantumTheory.schwinger` | Schwinger functions: Wightman functions at Euclidean points |

## Interaction, supersymmetry, theorem

| Lean | Physics |
|---|---|
| `QuantumTheory.twoPoint` | ⟨tr λ̄λ̄ tr λλ⟩ connected |
| `Interacting` | this function is not zero and has no power-like scaling limit at short distance, and the four-point functions of tr Fλ do not factorize |
| `QuantumTheory.supercurrent` | S^μ = F_{ρσ} (z γ^ρ γ^σ γ^μ + y γ^μ γ^ρ γ^σ) λ; the second term is the anomaly |
| `IsChargeSequence` | test functions for ∫ d³x, averaged over a short time |
| `Supersymmetry` | Q_α with the N = 1 algebra, QΩ = 0, Q = ∫ S⁰ d³x, and [Q, tr λλ] ∝ F_{ρσ} γ^ρ γ^σ λ |
| `TimeOrdered` | test functions supported at ordered Euclidean times |
| `SuperYangMills` | the theorem |
