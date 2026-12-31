import TargetReconstruction.Statements.BareLabels
import TargetReconstruction.TurnDefect

/-!
# Bare polynomials: the steps of the proofs

Closed statements, proved in the other files of this directory.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

/-! ## The finite group -/

/-- A right angle is an integer matrix; its columns are signed unit vectors. The matrix is unique. -/
def AngleMatrix : Prop :=
  ∀ A B : SL2, RightAngle A B → ∃! M : Matrix (Fin 4) (Fin 4) ℤ, Turns A B (M.map Int.cast)

/-- The entries: each column and each row has exactly one entry that is not zero, and it is `1` or `-1`. -/
def AngleEntries : Prop :=
  ∀ (A B : SL2) (M : Matrix (Fin 4) (Fin 4) ℤ), RightAngle A B → Turns A B (M.map Int.cast) →
    M * Mᵀ = 1 ∧ Mᵀ * M = 1 ∧ ∃ (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ), (∀ i, s i = 1 ∨ s i = -1) ∧ ∀ l i, M l i = if l = σ i then s i else 0

/-- Products, and the exchange by the reflection. -/
def AngleGroup : Prop :=
  (∀ A B A' B' : SL2, RightAngle A B → RightAngle A' B' → RightAngle (A * A') (B * B')) ∧ (∀ A B : SL2, RightAngle A B → RightAngle A⁻¹ B⁻¹) ∧
  (∀ (A B A' B' : SL2) (M M' : Matrix (Fin 4) (Fin 4) ℤ), Turns A B (M.map Int.cast) → Turns A' B' (M'.map Int.cast) → Turns (A * A') (B * B') ((M * M').map Int.cast)) ∧
  (∀ (A B A' B' : SL2) (M : Matrix (Fin 4) (Fin 4) ℤ), IsConj B A' → IsConj A B' → Turns A B (M.map Int.cast) → Turns A' B' ((flipMatrix * M * flipMatrix).map Int.cast)) ∧
  {g : SL2 × SL2 | RightAngle g.1 g.2}.Finite

/-! ## The labels -/

/-- The turns of bare polynomials: linear maps, with the group law. -/
def BareTurnMap : Prop :=
  ∃ t : SL2 → SL2 → Bare →ₗ[ℂ] Bare, (∀ A B, RightAngle A B → ∀ v v', BareTurned A B v v' ↔ v' = t A B v) ∧ t 1 1 = LinearMap.id ∧
    ∀ A B A' B', RightAngle A B → RightAngle A' B' → t (A * A') (B * B') = t A B ∘ₗ t A' B'

/-- The adjoint of bare polynomials: antilinear, an involution, and it exchanges the two spin groups. -/
def BareAdjointMap : Prop :=
  ∃ θ : Bare →ₛₗ[starRingEnd ℂ] Bare, (∀ v v', BareReflected v v' ↔ v' = θ v) ∧ (∀ v, θ (θ v) = v) ∧
    ∀ A B A' B' : SL2, RightAngle A B → IsConj B A' → IsConj A B' → ∀ v v', BareTurned A B v v' → BareTurned A' B' (θ v) (θ v')

/-- Bare polynomials have a countable basis. -/
def BareCountable : Prop := ∃ b : ℕ → Bare, Submodule.span ℂ (Set.range b) = ⊤

open Classical in
/-- The labels of the target: the group law, the parity, and the adjoint. -/
def LabelGroup : Prop :=
  labelTurn 1 1 1 = LinearMap.id ∧
  (∀ (A B A' B' : SL2) (M M' : Matrix (Fin 4) (Fin 4) ℤ), labelTurn (A * A') (B * B') (M * M') = labelTurn A B M ∘ₗ labelTurn A' B' M') ∧
  (∀ l, labelTurn (-1) (-1) 1 (Pi.single l 1) = (if l.fermionic then -1 else 1 : ℂ) • Pi.single l 1) ∧
  (∀ u v, labelAdjoint (u + v) = labelAdjoint u + labelAdjoint v) ∧ (∀ (z : ℂ) u, labelAdjoint (z • u) = conj z • labelAdjoint u) ∧ (∀ u, labelAdjoint (labelAdjoint u) = u) ∧
  ∀ (A B A' B' : SL2) (M : Matrix (Fin 4) (Fin 4) ℤ), RightAngle A B → IsConj B A' → IsConj A B' → Turns A B (M.map Int.cast) →
    ∀ u, labelAdjoint (labelTurn A B M u) = labelTurn A' B' (flipMatrix * M * flipMatrix) (labelAdjoint u)

/-- What is symmetric in the indices of the field strength. -/
def symmetricLabels : Submodule ℂ (Field → ℂ) where
  carrier := {u | (∀ r, u (.bilinear r) = 0) ∧ ∀ ρ σ α, u (.strength ρ σ α) = u (.strength σ ρ α)}
  add_mem' := fun a b => ⟨fun r => by simp [a.1 r, b.1 r], fun ρ σ α => by simp [a.2 ρ σ α, b.2 ρ σ α]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ _ _ => rfl⟩
  smul_mem' := fun z _ a => ⟨fun r => by simp [a.1 r], fun ρ σ α => by simp [a.2 ρ σ α]⟩

/-- The symmetric labels are stable. -/
def SymmetricStable : Prop :=
  (∀ (A B : SL2) (M : Matrix (Fin 4) (Fin 4) ℤ), ∀ u ∈ symmetricLabels, labelTurn A B M u ∈ symmetricLabels) ∧ ∀ u ∈ symmetricLabels, labelAdjoint u ∈ symmetricLabels

/-! ## Reading -/

/-- The clauses `tame`, `parity`, `step` of `RawArray` for a bare polynomial, and linearity. `v'` is `v` with the opposite sign of all gluinos. -/
def BareReading : Prop :=
  ∀ (N : ℕ+) (x : Lattice N),
    (∀ U, ∃ L : Bare →ₗ[ℂ] Grassmann N, ∀ v, L v = bareField x U v) ∧
    (∀ v (l : Grassmann N →ₗ[ℂ] ℂ), Measurable (fun U => l (bareField x U v)) ∧ ∃ C, ∀ U, ‖l (bareField x U v)‖ ≤ C) ∧
    ∀ v v' U, BareTurned (-1) (-1) v v' → bareField x U v' = gluinoParity (bareField x U v) ∧
      ∀ μ, stepGluino μ (bareField x (stepLinks μ U) v) = bareField (x + unitStep μ) U (open Classical in if AtSeam μ x then v' else v)

/-- The same clauses for the target labels: the fields `Z` times `latticeField`. -/
def TargetReading : Prop :=
  ∀ (N : ℕ+) (Z : Matrix Field Field ℂ), (∀ l l', ¬ (l.fermionic ↔ l'.fermionic) → Z l l' = 0) → (∀ ρ σ α k, Z (.strength ρ σ α) k = -Z (.strength σ ρ α) k) →
    ∃ L : (Field → ℂ) →ₗ[ℂ] (Lattice N → GaugeField (N*2) → Grassmann N), (∀ l x U, L (Pi.single l 1) x U = ∑ k, Z l k • latticeField x U k) ∧ (∀ u ∈ symmetricLabels, L u = 0) ∧
      (∀ u x (l : Grassmann N →ₗ[ℂ] ℂ), Measurable (fun U => l (L u x U)) ∧ ∃ C, ∀ U, ‖l (L u x U)‖ ≤ C) ∧
      ∀ u x U, L (labelTurn (-1) (-1) 1 u) x U = gluinoParity (L u x U) ∧
        ∀ μ, stepGluino μ (L u x (stepLinks μ U)) = L (open Classical in if AtSeam μ x then labelTurn (-1) (-1) 1 u else u) (x + unitStep μ) U

/-- **A turn in a coordinate plane, site by site**, with the sign at the seam. -/
def BareQuarter : Prop :=
  ∀ (N : ℕ+) (i j : Fin 4), i ≠ j → ∀ A B : SL2, QuarterLift i j A B → ∀ v v' : Bare, BareTurned A B v v' → ∀ (x : Lattice N) (U : GaugeField (N*2)),
    quarterGluino i j (bareField x (quarterLinks i j U) v) =
      (open Classical in if AtQuarterSeam j x then gluinoParity (bareField (quarterSite i j x) U v') else bareField (quarterSite i j x) U v')

end
end TargetReconstruction
