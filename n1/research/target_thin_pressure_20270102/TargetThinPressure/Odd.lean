import TargetThinPressure.AllOrders

/-! The physical component space has even dimension. Odd words integrate to zero before the gauge integral. -/

namespace TargetThinPressure
noncomputable section
open Paper Matrix MeasureTheory TargetThinGluino TargetThinNull TargetThinAnnihilator
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetReconstruction

theorem parity_product (P : List (Component N)) :
    gluinoParity (word P) = (-1:ℂ) ^ P.length • word P := by
  induction P with
  | nil => simp [word]
  | cons i P ih =>
    change gluinoParity (gen i * word P) = (-1:ℂ) ^ (P.length+1) • (gen i * word P)
    rw [map_mul,parity_gen,ih,neg_mul,mul_smul_comm,pow_succ,mul_neg_one,neg_smul]

theorem probe_odd (A : FieldOp N) (P : List (Component N)) (h : Odd P.length) :
    probe A P = 0 := by
  have e := parity_gaussian A (word P)
  rw [parity_product,h.neg_one_pow,neg_one_smul,mul_neg,map_neg] at e
  unfold probe
  exact neg_eq_self.mp e

end
end TargetThinPressure

#print axioms TargetThinPressure.parity_product
#print axioms TargetThinPressure.probe_odd
