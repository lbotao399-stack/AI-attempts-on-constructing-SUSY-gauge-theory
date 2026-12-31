import ChargeLimit.MassSpectrum

/-! The exponential price of changing the squared mass. The estimate
between arbitrary endpoints gives strict monotonicity as well. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Pressure
variable {s m : ℝ}

lemma factor_gap (hs : 0 ≤ s) (ht : s ≤ m) (hl : m ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    factor s x * Real.exp ((m^2-s^2)*(1-x)) ≤ factor m x := by
  let u := (m^2-s^2)*(1-x)
  have hn := factor_nonneg (m:=m) ⟨hs.trans ht,hl⟩ hx
  have he : factor m x * (-u+1) - factor s x =
      (m^2-s^2)*(1-m^2)*(1-x)^2 := by unfold factor u; ring
  have hp : 0 ≤ m^2-s^2 := by nlinarith
  have hg := sub_nonneg.mp (he.symm ▸ mul_nonneg
    (mul_nonneg hp (complement (hs.trans ht) hl)) (sq_nonneg (1-x)) :
    0 ≤ factor m x * (-u+1) - factor s x)
  have hb := hg.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) hn)
  rwa [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at hb

theorem weight_gap (hs : 0 ≤ s) (ht : s ≤ m) (hl : m ≤ 1) (A : Matrix n n ℂ) :
    weight s A * Real.exp ((m^2-s^2) * (Fintype.card n - size A)) ≤ weight m A := by
  obtain ⟨f,hf,he,hw⟩ := spectrum A
  have hz : (Fintype.card n:ℝ) - size A = ∑ i, (1-f i) := by
    simp [Finset.sum_sub_distrib,he]
  rw [hw s ⟨hs,ht.trans hl⟩,hw m ⟨hs.trans ht,hl⟩,hz,Finset.mul_sum,Real.exp_sum,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun i _ => mul_nonneg
    (factor_nonneg ⟨hs,ht.trans hl⟩ (hf i)) (Real.exp_pos _).le)
      fun i _ => factor_gap hs ht hl (hf i)

end ChargeLimit.MassBound
