import NativeDelay.Words

/-! The period precedes the alphabet in both contact bridges. The original derivative orders work unchanged. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
open NativeBound
namespace NativeDelay

open LatticeGap (Factor wordWeight polyDim)
open LatticeDag.Symmetry (coeffL)
open WeightTurn
variable {tr : Trajectory} {s : ℕ → ℕ → Prop} {J : Columns} {d i N : ℕ} {v : Label}
variable {E : Region} {b : ℕ → Delay} {D : Renormalization tr}
variable {r : ℕ} {B : Label →ₗ[ℂ] Raw} {D' : Renormalization tr}
open LatticeDag LatticeDag.Ordered LatticeDag.BoundsSplit GoT
variable {D₀ D₁ : Renormalization (massless tr)}

variable {G : Set Label} {R : Renormalization tr} {z z₀ : Scalar}

theorem Common.contactN (e : Common D D') (a : ContactIsLowerN G R z D z₀) :
    ContactIsLowerN G R z D' z₀ := by
  obtain ⟨f,h⟩ := a
  refine ⟨f,?_⟩
  filter_upwards [e,h] with i b g
  intro S n δ M η s t u
  have eq : ∀ᶠ N in atTop, ∀ v ∈ S, D.ren i N v = D'.ren i N v :=
    (eventually_all_finite S.finite_toSet).mpr fun v _ => b v
  filter_upwards [eq,g S n δ M η s t u] with N p q
  intro w k
  rw [← word_equal p k.label]
  exact q w k

theorem Common.contact (e : Common D D') (a : ContactIsLower G R z D z₀) :
    ContactIsLower G R z D' z₀ := by
  obtain ⟨f,h⟩ := a
  refine ⟨f,?_⟩
  filter_upwards [e,h] with i b g
  intro S n δ M η s t u
  have eq : ∀ᶠ N in atTop, ∀ v ∈ S, D.ren i N v = D'.ren i N v :=
    (eventually_all_finite S.finite_toSet).mpr fun v _ => b v
  filter_upwards [eq,g S n δ M η s t u] with N p q
  intro w k
  rw [← word_equal p k.label]
  exact q w k

end NativeDelay

#print axioms NativeDelay.Common.contactN
#print axioms NativeDelay.Common.contact
