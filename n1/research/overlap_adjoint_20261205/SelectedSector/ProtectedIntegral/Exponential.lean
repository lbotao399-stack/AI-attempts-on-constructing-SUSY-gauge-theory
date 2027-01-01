import ProtectedIntegral.Linear

/-! The bounded exponential minus one retains the full vanishing coefficient, even when that coefficient is zero. The ceiling enters the derivative rate only. -/
namespace XuGap.ProtectedIntegral
noncomputable section
open scoped BigOperators

open FrozenLog (square square_scale)
open InteriorJets (fixed fixed_smooth)
open Filter Topology MeasureTheory
open WickJets (priced)
open scoped ContDiff
variable {c d t D B : ℝ} {v : Fin 3 → ℝ} {N : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E}
    {f : E → Fin 3 → ℝ} {F : E → ℂ}

open KernelJets (expense no_constant exp_error)
variable {z : ℂ}

theorem exponential (hd : 0 ≤ D) (b : ‖z‖ ≤ B) (p : priced N u D 1 F) :
    priced N u (expense N Complex.exp 0 * D*(1+B)) (‖z‖*Real.exp ‖z‖)
      (fun w => Complex.exp (-z * F w)-1) := by
  have h := (WickJets.constant N u (-z)).mul p
  rw [zero_add,norm_neg,mul_one] at h
  have t := zero_le_one.trans (show 1 ≤ 1+B from le_add_of_nonneg_right ((norm_nonneg _).trans b))
  have t₁ : 1 ≤ 1+B := le_add_of_nonneg_right ((norm_nonneg _).trans b)
  have tp : 0 < 1+B := zero_lt_one.trans_le t₁
  let x := ‖z‖/(1+B)
  have hx : 0 ≤ x := div_nonneg (norm_nonneg _) t
  have small : x ≤ 1 := (div_le_one tp).mpr (b.trans (le_add_of_nonneg_left zero_le_one))
  have ex : x*(1+B) = ‖z‖ := div_mul_cancel₀ _ tp.ne'
  have df := Complex.contDiff_exp.comp h.1
  have a := Real.exp_le_exp.mpr h.value
  refine ⟨df.sub contDiff_const,fun k hk => ?_⟩
  by_cases q : k = 0
  · subst k
    rw [norm_iteratedFDeriv_zero,pow_zero,one_mul]
    exact (exp_error _).trans (mul_le_mul h.value a (Real.exp_nonneg _) (norm_nonneg _))
  have hn : 1 ≤ k := by omega
  rw [no_constant (h:=fun w => Complex.exp (-z * F w)) df hn hk]
  refine (marked hx small t₁ hd h.1 (fun i _ hi => by rw [ex]; exact h.2 _ hi) hn hk).trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (div_le_self (norm_nonneg _) t₁) a (Real.exp_nonneg _) (norm_nonneg _))
    (pow_nonneg (by unfold expense; positivity) _)

end
end XuGap.ProtectedIntegral
#print axioms XuGap.ProtectedIntegral.exponential
