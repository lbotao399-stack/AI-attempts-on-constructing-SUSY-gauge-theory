import TargetPlaneJets.Monomial

/-! A homogeneous factor shifts every individual Taylor coefficient with exactly unit combinatorial weight. -/

namespace TargetPlaneJets
noncomputable section
open scoped ContDiff
open Finset
variable {d r : ℕ}
def coefficient (i : ℕ) (g : ℝ → ℂ) : ℂ := iteratedDeriv i g 0 / (i.factorial:ℂ)

theorem scalar (i : ℕ) (z : ℂ) {g : ℝ → ℂ} (s : ContDiff ℝ i g) :
    coefficient i (fun t => z * g t) = z * coefficient i g := by
  rw [coefficient,coefficient,iteratedDeriv_const_mul z s.contDiffAt,mul_div_assoc]

theorem shift_coefficient (i k : ℕ) {g : ℝ → ℂ} (s : ContDiff ℝ i g) :
    coefficient i (monomial k * g) = if k ≤ i then coefficient (i-k) g else 0 := by
  rw [coefficient,iteratedDeriv_mul (monomial_regular k i).contDiffAt s.contDiffAt]
  by_cases h : k ≤ i
  · rw [if_pos h,Finset.sum_eq_single k]
    · rw [monomial_at_zero,if_pos rfl,factorial_ratio _ _ h,coefficient]
    · intro j _ u
      rw [monomial_at_zero,if_neg u,mul_zero,zero_mul]
    · exact fun e => False.elim (e (mem_range.mpr (Nat.lt_succ_of_le h)))
  · rw [if_neg h]
    refine (congrArg (fun z : ℂ => z / (i.factorial:ℂ)) ?_).trans (zero_div _)
    exact sum_eq_zero fun j hj => by
      have v : j ≠ k := by rw [mem_range] at hj; omega
      rw [monomial_at_zero,if_neg v,mul_zero,zero_mul]

end
end TargetPlaneJets

#print axioms TargetPlaneJets.coefficient
#print axioms TargetPlaneJets.scalar
#print axioms TargetPlaneJets.shift_coefficient
