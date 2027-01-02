import TargetThinGluino.Contraction

/-! The column of the charge matrix has one entry of modulus one. No spin or colour multiplicity enters the estimate. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

def mate (b : Fin 4) : Fin 4 := ![1,0,3,2] b

def partner (j : Component N) : Component N := (j.1, mate j.2.1, j.2.2)

theorem charge_unique {r j : Component N} (h : r ≠ partner j) :
    charge N r j = 0 := by
  by_cases hx : r.1 = j.1
  · by_cases hq : r.2.2 = j.2.2
    · have hs : r.2.1 ≠ mate j.2.1 := by
        intro hs
        exact h (Prod.ext hx (Prod.ext hs hq))
      have z (a b : Fin 4) (hab : a ≠ mate b) : chargeConj a b = 0 := by
        fin_cases a <;> fin_cases b <;> first | rfl | exact (hab rfl).elim
      simp [charge, onSpin, hx, z _ _ hs]
    · simp [charge, onSpin, hq, Matrix.one_apply]
  · simp [charge, onSpin, hx]

theorem charge_norm (j : Component N) : ‖charge N (partner j) j‖ = 1 := by
  have z (b : Fin 4) : ‖chargeConj (mate b) b‖ = 1 := by
    fin_cases b <;> simp [chargeConj, mate]
  simp [charge, onSpin, partner, z]

theorem contact_norm (U : Links N) (i j : Component N) :
    ‖contact (charge N) (dirac U) i j‖ = ‖(1 - dirac U) i (partner j)‖ := by
  rw [contact, Matrix.mul_apply, Finset.sum_eq_single (partner j)]
  · rw [Matrix.neg_apply, norm_mul, norm_neg, charge_norm, mul_one]
  · intro r _ h
    rw [Matrix.neg_apply, charge_unique h, neg_zero, mul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

end
end TargetThinGluino

#print axioms TargetThinGluino.mate
#print axioms TargetThinGluino.partner
#print axioms TargetThinGluino.charge_unique
#print axioms TargetThinGluino.charge_norm
#print axioms TargetThinGluino.contact_norm
