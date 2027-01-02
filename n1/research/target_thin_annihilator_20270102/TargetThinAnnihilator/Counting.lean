import TargetThinAnnihilator.Orders

/-! The full count is a falling factorial in the number of local coordinates. The bound only requires the admissible terminal probes. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
variable (f : Grass n →ₗ[ℂ] ℂ)
variable {v : List n → ℝ}
omit [Fintype n] in
theorem tariff_bound (s : Finset n) (P : List n) (k : ℕ) {B : ℝ}
    (hv : ∀ l, orders s k l → v (P ++ l) ≤ B) :
    tariff v s P k ≤ (s.card.descFactorial (2*k) : ℝ) * B := by
  induction k generalizing s P with
  | zero =>
    have hh : orders s 0 [] := by simp [orders]
    simpa [tariff] using hv [] hh
  | succ k ih =>
    rw [tariff]
    calc
      _ ≤ ∑ _i ∈ s, (((s.card - 1 : ℕ) : ℝ) *
          ((((s.card-2).descFactorial (2*k)) : ℝ) * B)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.card_erase_of_mem hi
        calc
          _ ≤ ∑ _j ∈ s.erase i, ((((s.card-2).descFactorial (2*k)) : ℝ) * B) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hcard : ((s.erase i).erase j).card = s.card - 2 := by
              have := spent_card hi hj
              omega
            rw [← hcard]
            apply ih
            intro l hl
            simpa only [List.append_assoc, List.cons_append, List.nil_append] using
              hv (i::j::l) (prepend hi hj hl)
          _ = _ := by rw [Finset.sum_const, hi', nsmul_eq_mul]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, desc_step]; push_cast; ring

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.tariff_bound
