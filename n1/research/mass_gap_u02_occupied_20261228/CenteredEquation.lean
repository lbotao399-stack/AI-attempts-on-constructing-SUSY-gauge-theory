import XuGap.ExteriorEquation
import XuGap.CenteredAction

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The centered and uncentered tests on one massless ket
-/

variable {n : ℕ} [NeZero n] {β : ℝ} {U : Config n}

def original (U : Config n) : Ket (Slot n) := fieldKet U masslessTuning

theorem original_empty : original U 1 = vacuum U masslessTuning := field_empty _ _

theorem original_remove (ha : gaugeDensity β U ≠ 0)
    (z : Test (Slot n)) (a : Bra (Slot n)) :
    original U (remove z a) = original U (raw (z ᵥ* (charge * overlap U)) a) := by
  have h := field_contract (m := masslessTuning) ha z a
  rw [majoranaMatrix,massive_zero] at h
  exact h.symm

theorem original_centered (ha : gaugeDensity β U ≠ 0)
    (f : Test (Slot n)) (a : Bra (Slot n)) :
    original U (centered charge f a) = original U (raw (f ᵥ* (1-overlap U)) a) := by
  rw [centered_apply,map_add,original_remove ha,Matrix.vecMul_vecMul,
    ← mul_assoc,charge_square,neg_mul,one_mul,Matrix.vecMul_neg,Matrix.vecMul_sub,
    Matrix.vecMul_one,map_sub,map_neg,LinearMap.sub_apply,LinearMap.neg_apply,
    map_sub,map_neg,sub_eq_add_neg]

theorem annihilator (ha : gaugeDensity β U ≠ 0) (f : Test (Slot n)) (a : Bra (Slot n)) :
    original U (centered charge (f ᵥ* overlap U) a) =
      -original U (remove (f ᵥ* ((1-overlap U)*charge)) a) := by
  rw [original_centered ha,original_remove ha,Matrix.vecMul_vecMul,
    Matrix.vecMul_vecMul,mul_assoc,← mul_assoc charge charge,charge_square,
    neg_mul,one_mul,mul_neg,Matrix.vecMul_neg,map_neg,LinearMap.neg_apply,map_neg,neg_neg]
  rw [mul_sub,sub_mul,mul_one,one_mul]

#print axioms XuGap.OriginalMeasure.Occupied.original_empty
#print axioms XuGap.OriginalMeasure.Occupied.original_remove
#print axioms XuGap.OriginalMeasure.Occupied.original_centered
#print axioms XuGap.OriginalMeasure.Occupied.annihilator

end XuGap.OriginalMeasure.Occupied
