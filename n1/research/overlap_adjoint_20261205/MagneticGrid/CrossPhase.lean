import MovePrice

/-!
# Unitary reversals and central commutation phases
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Finset
open XuGap.ActualMagneticSignedPaths (Step)
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {R : E →ₗ[ℂ] F} {T : Directions E} {S : Directions F} {b : ℝ}

def crossCost (U V : UnitaryStep E) (b : ℝ) := ∀ v, ‖U (V v) - V (U v)‖ ≤ b*‖v‖

theorem cross_reorder {U V : UnitaryStep E} (a : crossCost U V b) : crossCost V U b := by
  intro v
  rw [norm_sub_rev]
  exact a v

theorem cross_reverse {U V : UnitaryStep E} (a : crossCost U V b) : crossCost U V.symm b :=
  inverse_move (R:=U.toLinearEquiv.toLinearMap) (U:=V) (V:=V) a

theorem cross_turn {U V : UnitaryStep E} (a : crossCost U V b) (p q : Bool) :
    crossCost (if p then U.symm else U) (if q then V.symm else V) b := by
  cases p <;> cases q
  · exact a
  · exact cross_reverse a
  · exact cross_reorder (cross_reverse (cross_reorder a))
  · exact cross_reverse (cross_reorder (cross_reverse (cross_reorder a)))

theorem cross_trivial (U V : UnitaryStep E) (hb : 0 ≤ b)
    (a : ∀ v, U (V v) = V (U v)) : crossCost U V b := by
  intro v
  rw [a,sub_self,norm_zero]
  exact mul_nonneg hb (norm_nonneg _)

theorem cross_phase (U V : UnitaryStep E) (c : ℂ) (h : ‖c-1‖ ≤ b)
    (a : ∀ v, U (V v) = c • V (U v)) : crossCost U V b := by
  intro v
  have t : U (V v)-V (U v) = (c-1) • V (U v) := by rw [a,sub_smul,one_smul]
  rw [t,norm_smul,V.norm_map,U.norm_map]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.cross_reorder
#print axioms XuGap.MagneticGrid.cross_reverse
#print axioms XuGap.MagneticGrid.cross_turn
#print axioms XuGap.MagneticGrid.cross_trivial
#print axioms XuGap.MagneticGrid.cross_phase
