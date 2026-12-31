import TargetReconstruction.Statements.Auxiliary
import Paper.Theory

/-!
# A split of `AuxiliaryPositive` into closed statements (Step 5, exact part)

**No node is proved here.** This file only has statements. `Auxiliary/Split.lean` proves the composition: `Fibre` from `HeatFlow`, `FlowGram`, `Symmetries`, `SeamMove`, `HeatSplit`, `MassGram`, `BerezinGram`,
and `AuxiliaryPositive` from `Fibre`, `HaarGram`, `TameIntegrand`. `AuxiliaryPositive` stays a hypothesis everywhere else, and Step 5 is not finished.

**The route, without Fock space.** All in the Grassmann algebra of the target. Put `Φ_u = w_u exp (½ ψ A_u ψ)` with the weight and the matrix of `Statements/Auxiliary.lean`
(`tanh (uH/2)` in place of the sign, `det (cosh (uH/2))^(1/2)` in the weight). Then `Φ' = L Φ` with a constant operator `L` that is linear in the links (`HeatFlow`, `heat`):
`L = ½ ψ [C(W-W*)/4] ψ + ψ [C W* C⁻¹/2] ∂ + ½ ∂ [W* C⁻¹] ∂ - tr W/4`, where `W` is the Wilson operator. So `L` splits at the two planes as the Wilson operator does: one part for each half, and products
`θ(V) V` over the links of the gluino that cross a plane (`HeatSplit`). A family of the form `∑ θ (Y a i) * Y a j` keeps this form under such a flow for `0 ≤ u` (`FlowGram`, with the matrix core `MatrixFlow`), and its Berezin
integral is a Gram matrix up to one constant (`BerezinGram`). The mass is a factor at each site and is not in the flow (`MassGram`). Before the split a change of sign of the gluino on one row moves the seam into a plane
(`SeamMove`). The last step is the integral over the links (`HaarGram`, `TameIntegrand`).

**Which nodes serve which route.** The other route (packets 178, 187 and the packing and roster drafts) finds the positivity in Fock space and has to be carried to the closed form. Both routes meet at `Fibre`: finitely many
configurations that agree on the links in the planes.
* For both routes: `HaarGram`, `TameIntegrand`, and `auxiliaryPositive_of`.
* Only for this route: `HeatFlow`, `MatrixFlow`, `FlowGram`, `BerezinGram`, `Symmetries`, `SeamMove`, `HeatSplit`, `MassGram`, and `fibre_of`.

**Who has what.** The Fock route is upstream's. For `HaarGram`, `integral_reflected_split` of Renko6626 (`overlap_actual_source_20261231/auxiliary-boundary`) already has the split of the Haar measure; it is to be
imported, not proved again. `TameIntegrand` is not claimed in a public place when this file is written; see #1639 for claims. No proof of a node is started with this file.
-/
namespace TargetReconstruction.Step05
open Matrix Complex MeasureTheory Paper
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {n ι : Type} [Fintype n] [DecidableEq n]

/-- `x` is even (`s = 1`) or odd (`s = -1`). -/
def OfParity (s : ℤˣ) (x : Grass n) : Prop := CliffordAlgebra.involute x = ((s : ℤ) : ℂ) • x
/-- The left derivative by the generator `p`. -/
def leftDeriv (p : n) : Grass n →ₗ[ℂ] Grass n := CliffordAlgebra.contractLeft (LinearMap.proj p)
/-- The operator of the flow, for `C` and `W = Γ H`: `½ ψ C(W-W*)/4 ψ + ψ (C W* C⁻¹/2) ∂ + ½ ∂ W* C⁻¹ ∂ - tr W / 4`. Here `C⁻¹ = -C`. -/
def heat (C W : Matrix n n ℂ) : Grass n →ₗ[ℂ] Grass n :=
  LinearMap.mulLeft ℂ (Paper.form ((1/4:ℂ) • (C * (W - star W)))) + ∑ p, ∑ q, (-(1/2:ℂ) * (C * star W * C) p q) • LinearMap.mulLeft ℂ (gen p) ∘ₗ leftDeriv q
    + ∑ p, ∑ q, (-(1/2:ℂ) * (star W * C) p q) • leftDeriv p ∘ₗ leftDeriv q - (trace W / 4) • LinearMap.id
/-- `det (cosh (uH/2))^(1/2) exp (½ ψ C (1 + Γ tanh (uH/2))/2 ψ)`. -/
def heatState (C Γ H : Matrix n n ℂ) (u : ℝ) : Grass n :=
  ((Real.exp ((trace (cfc (fun h : ℝ => Real.log (Real.cosh (u*h/2))) H)).re / 2) : ℝ) : ℂ) •
    gaussianOn (C * ((1/2:ℝ) • (1 + Γ * cfc (fun h : ℝ => Real.tanh (u*h/2)) H)))

/-- The families `(i,j) ↦ ∑ a, θ (Y a i) * Y a j` with `Y a i` in `A`; the parity of `Y a i` does not depend on `i`. -/
def Gram (θ : Grass n → Grass n) (A : Subalgebra ℂ (Grass n)) (Φ : ι → ι → Grass n) : Prop :=
  ∃ (k : ℕ) (s : Fin k → ℤˣ) (Y : Fin k → ι → Grass n), (∀ a i, Y a i ∈ A ∧ OfParity (s a) (Y a i)) ∧ ∀ i j, Φ i j = ∑ a, θ (Y a i) * Y a j

/-! ## General mathematics -/

/-- **(G1) The Gaussian with the closed form solves the linear equation.** -/
def HeatFlow : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (C Γ H : Matrix n n ℂ), C * C = -1 → Cᵀ = -C → C.map star = C → Γ * Γ = 1 → star H = H →
    (C * (Γ * H))ᵀ = -(C * (Γ * H)) → star Γ = Γ → (C * Γ)ᵀ = -(C * Γ) →
      ∀ (φ : Grass n →ₗ[ℂ] ℂ) (u : ℝ), HasDerivAt (fun t => φ (heatState C Γ H t)) (φ (heat C (Γ * H) (heatState C Γ H u))) u

/-- **(G2) A flow of the form `M' = G M + M G* + ∑ V M V*` keeps positive matrices.** -/
def MatrixFlow : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℕ) (G : Matrix κ κ ℂ) (V : Fin c → Matrix κ κ ℂ) (M : ℝ → Matrix κ κ ℂ),
    (∀ a b u, HasDerivAt (fun t => M t a b) ((G * M u + M u * Gᴴ + ∑ e, V e * M u * (V e)ᴴ) a b) u) → (M 0).PosSemidef → ∀ u, 0 ≤ u → (M u).PosSemidef

/-- What is used of an operator equation: its action on products of the two halves. The `D i` keep the parity, the `V e i` change it. -/
def SplitBy (θ : Grass n → Grass n) (A : Subalgebra ℂ (Grass n)) (L : ι → ι → Grass n →ₗ[ℂ] Grass n) : Prop :=
  ∃ (c : ℕ) (D : ι → Grass n →ₗ[ℂ] Grass n) (V : Fin c → ι → Grass n →ₗ[ℂ] Grass n),
    (∀ i s, ∀ x ∈ A, OfParity s x → (D i x ∈ A ∧ OfParity s (D i x)) ∧ ∀ e, V e i x ∈ A ∧ OfParity (-s) (V e i x)) ∧
    ∀ i j s, ∀ x ∈ A, ∀ y ∈ A, OfParity s x → OfParity s y → L i j (θ x * y) = θ (D i x) * y + θ x * D j y + ∑ e, θ (V e i x) * V e j y

/-- **(G3) The same in the Grassmann algebra** (from (G2) in a basis of `A`, and uniqueness for linear equations). -/
def FlowGram : Prop :=
  ∀ (n ι : Type) [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] (θ : Grass n → Grass n) (A : Subalgebra ℂ (Grass n)) (L : ι → ι → Grass n →ₗ[ℂ] Grass n) (Φ : ℝ → ι → ι → Grass n),
    (∀ x y, θ (x + y) = θ x + θ y) → (∀ (z : ℂ) x, θ (z • x) = conj z • θ x) → SplitBy θ A L →
    (∀ i j (φ : Grass n →ₗ[ℂ] ℂ) u, HasDerivAt (fun t => φ (Φ t i j)) (φ (L i j (Φ u i j))) u) → Gram θ A (Φ 0) → ∀ u, 0 ≤ u → Gram θ A (Φ u)

/-! ## The lattice of the target -/

variable {N : ℕ+}
/-- The gluino in the closed past, with the row of sites at the seam. -/
def halfSites (N : ℕ+) : Subalgebra ℂ (Grassmann N) :=
  Algebra.adjoin ℂ {g : Grassmann N | ∃ x α a, ((x 3).valMinAbs < 0 ∨ x 3 = ((N.val/2 : ℕ) : ZMod N.val)) ∧ g = gluino (x,α,a)}
/-- The gluino of the observables. -/
def pastSites (N : ℕ+) : Subalgebra ℂ (Grassmann N) := Algebra.adjoin ℂ {g : Grassmann N | ∃ x α a, (x 3).valMinAbs < 0 ∧ g = gluino (x,α,a)}
/-- The change of the sign of the gluino at the row of the seam. It moves the seam into the plane of the reflection. -/
def rowSign (N : ℕ+) : FieldOp N := diagonal fun p => if p.1 3 = ((N.val/2 : ℕ) : ZMod N.val) then -1 else 1
/-- The hermitian Wilson operator with the seam in the plane. -/
def movedWilson (U : GaugeField N) : FieldOp N := rowSign N * hermitianWilson (seam N) U * rowSign N
/-- The links `U i j` are `x j` in the closed past, and the reflected links are `x i` there. -/
def Glued {k : ℕ} (U : Fin k → Fin k → GaugeField (N*2)) (x : Fin k → GaugeField (N*2)) : Prop :=
  ∀ i j e, PastLink e → U i j e = x j e ∧ mirrorLinks (U i j) e = x i e

/-- **(L1) Symmetries of the operator, for all links.** -/
def Symmetries : Prop := ∀ (N : ℕ+) (U : GaugeField N), star (hermitianWilson (seam N) U) = hermitianWilson (seam N) U ∧
  (onSpin chargeConj * (onSpin gammaFive * movedWilson U))ᵀ = -(onSpin chargeConj * (onSpin gammaFive * movedWilson U))
/-- **(L2) The seam is moved**, for observables without the row of the seam; and the mass is a factor. -/
def SeamMove : Prop :=
  ∀ (N : ℕ+) (u m : ℝ) (U : GaugeField N) (θ : Grassmann N → Grassmann N), Even N.val → IsMirror θ → ∀ x ∈ pastSites N, ∀ y ∈ pastSites N,
    (auxWeight u U : ℂ) * berezin (gaussian (onSpin chargeConj * auxOperator u m U) * (θ x * y)) =
      berezin (gaussian (m • onSpin chargeConj) * heatState (onSpin chargeConj) (onSpin gammaFive) (movedWilson U) u * (θ x * y))
/-- **(L3) The operator of the flow splits at the two planes.** -/
def HeatSplit : Prop :=
  ∀ (N : ℕ+) (θ : Grassmann N → Grassmann N) (k : ℕ) (U : Fin k → Fin k → GaugeField (N*2)) (x : Fin k → GaugeField (N*2)), Even N.val → IsMirror θ → Glued U x →
    SplitBy θ (halfSites N) fun i j => heat (onSpin chargeConj) (onSpin gammaFive * movedWilson (fermionLinks (U i j)))
/-- **(L4) The factor of the mass** (`m = 1/2` and `Φ = 1` is the start of the flow). -/
def MassGram : Prop :=
  ∀ (N : ℕ+) (θ : Grassmann N → Grassmann N) (m : ℝ) (ι : Type) [Fintype ι] (Φ : ι → ι → Grassmann N), Even N.val → IsMirror θ →
    Gram θ (halfSites N) Φ → Gram θ (halfSites N) fun i j => gaussian (m • onSpin chargeConj) * Φ i j
/-- **(L5) The Berezin integral over the two halves.** The number `κ` is `1` or `-1`; it depends on the order of the generators in `berezin`. -/
def BerezinGram : Prop :=
  ∀ (N : ℕ+) (θ : Grassmann N → Grassmann N), Even N.val → IsMirror θ → ∃ κ : ℝ, κ ≠ 0 ∧ ∀ (ι : Type) [Fintype ι] (Φ : ι → ι → Grassmann N) (X : ι → Grassmann N),
    Gram θ (halfSites N) Φ → (∀ i, X i ∈ halfSites N) → ∃ r : ℝ, 0 ≤ r ∧ ∑ i, ∑ j, berezin (Φ i j * (θ (X i) * X j)) = (κ * r : ℝ)
/-- **(L6) The integral over the links.** Every plaquette lies in one closed half, so no positivity of the cutoff `c` is used beyond `0 ≤ c`. -/
def HaarGram : Prop :=
  ∀ (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (f : GaugeField (N*2) → ℂ), IsCutoff c → Measurable f → (∃ K, ∀ U, ‖f U‖ ≤ K) →
    (∀ (k : ℕ) (U : Fin k → Fin k → GaugeField (N*2)) (x : Fin k → GaugeField (N*2)) (a : Fin k → ℝ), Glued U x → ∃ r : ℝ, 0 ≤ r ∧ ∑ i, ∑ j, (a i * a j : ℂ) * f (U i j) = r) →
      ∃ r : ℝ, 0 ≤ r ∧ ∫ U, (wilsonWeight β c U : ℂ) * f U ∂gaugeMeasure (N*2) = r
/-- The integrand without the Wilson weight. -/
def integrand (u m : ℝ) (F : GaugeField (N*2) → Grassmann N) (U : GaugeField (N*2)) : ℂ :=
  (auxWeight u (fermionLinks U) : ℂ) * berezin (gaussian (onSpin chargeConj * auxOperator u m (fermionLinks U)) * F U)
/-- **(L7) The integrand is measurable and bounded.** -/
def TameIntegrand : Prop :=
  ∀ (N : ℕ+) (u m : ℝ) (θ : Grassmann N → Grassmann N), IsMirror θ → ∀ X X' : GaugeField (N*2) → Grassmann N, InPast X → InPast X' →
    Measurable (integrand u m fun U => θ (X (mirrorLinks U)) * X' U) ∧ ∃ K, ∀ U, ‖integrand u m (fun U => θ (X (mirrorLinks U)) * X' U) U‖ ≤ K

/-! ## The composition -/

/-- The statement on one fibre: finitely many configurations with common links in the planes. -/
def Fibre : Prop :=
  ∀ (N : ℕ+) (θ : Grassmann N → Grassmann N), Even N.val → IsMirror θ → ∃ κ : ℝ, κ ≠ 0 ∧
    ∀ (u m : ℝ), 0 ≤ u → ∀ (k : ℕ) (U : Fin k → Fin k → GaugeField (N*2)) (x : Fin k → GaugeField (N*2)) (X : Fin k → Grassmann N), Glued U x → (∀ i, X i ∈ pastSites N) →
      ∃ r : ℝ, 0 ≤ r ∧ ∑ i, ∑ j, integrand u m (fun _ => θ (X i) * X j) (U i j) = (κ * r : ℝ)

end
end TargetReconstruction.Step05
