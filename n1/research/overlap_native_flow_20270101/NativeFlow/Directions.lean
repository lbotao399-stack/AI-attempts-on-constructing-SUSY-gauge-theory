import NativeFlow.Profile

/-! With one test function, the degree of the profile multiplier is exactly the length of the derivative list, including repeated directions. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open VisibleFlow
namespace NativeFlow

variable {d : ℕ} {J : Label →ₗ[ℂ] Raw}

theorem count (i : Index Unit d) : (directions i).length = order (jet i) := by
  simp [directions,length_indices,order]

def writeAt (J : Label →ₗ[ℂ] Raw) (r : ℂ) (d : ℕ) :
    Rows Field Unit d →ₗ[ℂ] Native :=
  (emit J d).comp (scale r Unit d)

theorem direction (J : Label →ₗ[ℂ] Raw) (r : ℂ) (x : Rows Field Unit d) (γ : List (Fin 4)) :
    writeAt J r d x γ = r ^ γ.length • emit J d x γ := by
  rw [writeAt,LinearMap.comp_apply,emit_at,emit_at,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split
  next e =>
    rw [component,map_smul,map_smul,e,count]
  · exact (smul_zero _).symm

theorem degree (h : WeightTurn.Lift J) (r : ℂ) {n : ℕ} {x : Rows Field Unit d}
    (u : Supported n x) (γ : List (Fin 4)) :
    writeAt J r d x γ ∈ LatticeGap.polyDim (n - 2 * γ.length) :=
  emit_degree h (filtration r u) _

theorem phase_at (h : WeightTurn.Lift J) (r : ℂ) (x : Rows Field Unit d) (γ : List (Fin 4)) :
    writeAt J r d (action quarter Unit d x) γ = rawQuarter (writeAt J r d x γ) := by
  rw [direction,direction,emit_turn h,map_smul]

end NativeFlow

#print axioms NativeFlow.count
#print axioms NativeFlow.direction
#print axioms NativeFlow.degree
#print axioms NativeFlow.phase_at
