import LevelFlow.Weights
import LevelFlow.One

/-! Write every position coefficient back into the original finitely supported list of derivative directions. Equal derivative indices are added. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter
namespace LevelFlow

variable {d : ℕ} {J : Label →ₗ[ℂ] Raw}

abbrev Native := List (Fin 4) →₀ Raw

def directions (i : Index Unit d) := indices (jet i ())

def emit (J : Label →ₗ[ℂ] Raw) (d : ℕ) : Rows Field Unit d →ₗ[ℂ] Native :=
  ∑ i : Index Unit d, (Finsupp.lsingle (directions i)).comp
    (J.comp ((takeLabel (field i)).comp (LinearMap.proj i)))

theorem original_direction (i : Index Unit d) :
    directions i = LatticeDag.FieldNodes.dirs (jet i ()) := original_list _

theorem emit_at (J : Label →ₗ[ℂ] Raw) (x : Rows Field Unit d) (γ : List (Fin 4)) :
    emit J d x γ =
      ∑ i : Index Unit d, if γ = directions i then J (takeLabel (field i) (x i)) else 0 := by
  rw [emit,LinearMap.sum_apply,Finsupp.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change Finsupp.single (directions i) (J (takeLabel (field i) (x i))) γ = _
  simp [Finsupp.single_apply,eq_comm]

theorem emit_turn (h : WeightTurn.Lift J) (x : Rows Field Unit d) (γ : List (Fin 4)) :
    emit J d (action quarter Unit d x) γ = rawQuarter (emit J d x γ) := by
  rw [emit_at,emit_at,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  split
  · exact physical h _ _
  · exact (map_zero _).symm

theorem cost (i : Index Unit d) : field i + 2 * (directions i).length ≤ d := by
  rw [directions,length_indices]
  simpa [total,order] using bound i

end LevelFlow

#print axioms LevelFlow.original_direction
#print axioms LevelFlow.emit_at
#print axioms LevelFlow.emit_turn
#print axioms LevelFlow.cost
