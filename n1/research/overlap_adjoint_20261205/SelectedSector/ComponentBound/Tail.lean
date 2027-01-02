import ComponentBound.Disk

/-! The fourth root charges one event for each distinct three-colour block. Retain half the exponent for aggregation over marked appearances. -/
namespace XuGap.ComponentBound
noncomputable section
open scoped BigOperators

open Filter Topology MeasureTheory
open scoped ENNReal
open Guarded (factor fourth)
variable {K R D B μ : ℝ} {d n : ℕ}

theorem quarter (hk : 0 < K) (h : 12*K ≤ R^2) :
    (2*(1/(4*K))*K*3 - 1/(4*K)*R^2)/4 ≤ -R^2/(32*K) := by
  field_simp
  linarith

theorem old (hk : 0 < K) (h : 12*K ≤ R^2) (d : ℕ) :
    (ENNReal.ofReal (Real.exp ((2*(1/(4*K))*K*3 - 1/(4*K)*R^2)*d)))^(1/4:ℝ) ≤
      ENNReal.ofReal (Real.exp (-R^2/(32*K)*d)) := by
  rw [fourth,mul_div_right_comm]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (quarter hk h) (Nat.cast_nonneg _)))

theorem fresh (hk : 0 < K) (h : 12*K ≤ R^2) (hm : μ ≤ R^2/(64*K)) :
    factor (Fintype.card (Fin 3)) K (1/(4*K)) R μ ≤ Real.exp (-R^2/(64*K)) := by
  rw [factor,Fintype.card_fin,Nat.cast_ofNat]
  apply Real.exp_le_exp.mpr
  refine (add_le_add hm (quarter hk h)).trans_eq ?_
  ring

end
end XuGap.ComponentBound
#print axioms XuGap.ComponentBound.quarter
#print axioms XuGap.ComponentBound.old
#print axioms XuGap.ComponentBound.fresh
