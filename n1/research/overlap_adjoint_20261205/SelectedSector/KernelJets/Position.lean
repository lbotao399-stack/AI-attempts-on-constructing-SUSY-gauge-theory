import KernelJets.Budget

/-! The held displacement bound is for positive derivatives only. Supply the value separately from the actual Gaussian point, retaining a quadratic moment. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
variable {ι : Type} [Fintype ι]

def energy (z : ι → ℝ) := 1+∑ i, (z i)^2

theorem energy_one (z : ι → ℝ) : 1 ≤ energy z := le_add_of_nonneg_right (by positivity)

theorem energy_pos (z : ι → ℝ) : 0 < energy z := zero_lt_one.trans_le (energy_one z)

theorem component (z : ι → ℝ) (i : ι) : ‖z i‖ ≤ Real.sqrt (energy z) := by
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((Finset.single_le_sum (f := fun j => (z j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))

variable (Z : E → ι → ℝ) {R L : ℝ} (hr : 0 ≤ R) (hl : 0 ≤ L)
    (dz : ContDiff ℝ K Z)
    (velocity : ∀ k, 1 ≤ k → k ≤ K → ‖iteratedFDeriv ℝ k Z u‖ ≤ R*L^k)

include hr hl dz velocity in
theorem coordinate (i : ι) :
    priced K u L ((1+R)*Real.sqrt (energy (Z u))) (fun w => Z w i) := by
  let p : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change priced K u L _ (p ∘ Z)
  refine ⟨p.contDiff.comp dz,fun k hk => ?_⟩
  by_cases hz : k = 0
  · subst k
    rw [norm_iteratedFDeriv_zero,pow_zero,one_mul]
    exact (component (Z u) i).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _)
      (le_add_of_nonneg_right hr))
  have hn : (k : WithTop ℕ∞) ≤ K := by exact_mod_cast hk
  have small : ‖p‖ ≤ 1 := p.opNorm_le_bound zero_le_one fun v => by
    rw [one_mul]; exact norm_le_pi_norm v i
  refine (p.norm_iteratedFDeriv_comp_left dz.contDiffAt hn).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) small).trans ((velocity k (by omega) hk).trans ?_)
  rw [mul_comm]
  have one : 1 ≤ Real.sqrt (energy (Z u)) := by
    simpa using Real.sqrt_le_sqrt (energy_one (Z u))
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) one)) (pow_nonneg hl _)

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.energy
#print axioms XuGap.KernelJets.energy_one
#print axioms XuGap.KernelJets.energy_pos
#print axioms XuGap.KernelJets.component
#print axioms XuGap.KernelJets.coordinate
