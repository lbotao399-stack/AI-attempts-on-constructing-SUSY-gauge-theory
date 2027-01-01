import LevelFlow.Weights
import LevelFlow.One

/-! The undifferentiated polynomial column at a fixed reference level. No extra copy is added for integration by parts. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter
namespace LevelFlow

variable {d n : ℕ}

open scoped Classical

def anchor (d : ℕ) : Label →ₗ[ℂ] Rows Field Unit d :=
  LinearMap.pi fun i => if jet i = 0 then send (field i) else 0

theorem anchor_at (d : ℕ) (v : Label) (i : Index Unit d) :
    anchor d v i = if jet i = 0 then send (field i) v else 0 := by
  by_cases e : jet i = 0 <;> simp [anchor,e]

theorem anchor_turn (d : ℕ) (v : Label) :
    anchor d (lQuarter v) = action quarter Unit d (anchor d v) := by
  funext i
  change _ = quarter (field i) (anchor d v i)
  rw [anchor_at,anchor_at]
  split
  · exact sector _ _
  · exact (map_zero _).symm

theorem anchor_small {v : Label} (e : v ∈ Label.dim n) :
    Supported n (anchor d v) := by
  intro i h
  rw [anchor_at]
  split
  next p =>
    unfold total at h
    rw [p,order_zero] at h
    apply (Space _).subtype_injective
    exact (WeightTurn.part_zero e (show n < field i by omega)).trans (map_zero _).symm
  · rfl

theorem anchor_single {v : Label} (h : WeightTurn.PureWeight d v)
    {i : Index Unit d} (a : field i ≠ d) : anchor d v i = 0 := by
  rw [anchor_at]
  split
  · apply (Space _).subtype_injective
    change WeightTurn.part (field i) v = _
    rw [← h,WeightTurn.part_part,if_neg a.symm,map_zero]
  · rfl

end LevelFlow

#print axioms LevelFlow.anchor_at
#print axioms LevelFlow.anchor_turn
#print axioms LevelFlow.anchor_small
#print axioms LevelFlow.anchor_single
