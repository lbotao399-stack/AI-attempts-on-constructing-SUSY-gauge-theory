import KernelJets.Alternating
import WickJets.Array

/-! Control positive derivatives of each row in the sum norm, paying dimension only on marked rows. The undifferentiated rows have norm at most one at the evaluation point. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem positive_power {x : ℝ} (hx : 0 ≤ x) {j : ℕ} (hj : 1 ≤ j) :
    x ≤ (1+x)^j := le_trans (le_add_of_nonneg_left zero_le_one)
  (by simpa using pow_le_pow_right₀ (show 1 ≤ 1+x by linarith) hj)

omit [DecidableEq ι] in
theorem row (f : E → ι → ℝ) (hd : 0 ≤ D) (hb : 0 ≤ B)
    (h : ∀ i, priced K u D B (fun z => f z i)) (hz : ∑ i, ‖f u i‖ ≤ 1) :
    priced K u (D*(1+Fintype.card ι*B)) 1 (fun w => WithLp.toLp 1 (f w)) := by
  let L := (PiLp.continuousLinearEquiv 1 ℝ (fun _ : ι => ℝ)).symm.toContinuousLinearMap
  have size : ‖L‖ ≤ Fintype.card ι := by
    refine L.opNorm_le_bound (by positivity) fun v => ?_
    rw [one_norm]
    refine (Finset.sum_le_sum (fun i _ => show ‖L v i‖ ≤ ‖v‖ from norm_le_pi_norm v i)).trans_eq ?_
    simp
  have price := priced.pi f hd hb h
  change priced K u _ 1 (L ∘ f)
  refine ⟨L.contDiff.comp price.1,fun k hk => ?_⟩
  rw [mul_one]
  by_cases zero : k = 0
  · subst k
    rw [pow_zero,norm_iteratedFDeriv_zero,one_norm]
    exact hz
  have hn : (k : WithTop ℕ∞) ≤ K := by exact_mod_cast hk
  refine (L.norm_iteratedFDeriv_comp_left price.1.contDiffAt hn).trans ?_
  refine (mul_le_mul size (price.2 k hk) (norm_nonneg _) (Nat.cast_nonneg _)).trans ?_
  rw [mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (positive_power (by positivity) (by omega)) (by positivity)

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.positive_power
#print axioms XuGap.KernelJets.row
