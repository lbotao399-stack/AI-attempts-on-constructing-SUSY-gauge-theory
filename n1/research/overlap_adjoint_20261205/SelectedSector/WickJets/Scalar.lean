import WickJets.Rate
import Mathlib.Analysis.Complex.Basic

/-! Combine the actual complex input factors. Division by a path budget uses the zero case as a separate implication. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {x : E} {A B P Q : ℝ}

theorem priced.mul {f g : E → ℂ} (hf : priced K x A P f)
    (hg : priced K x B Q g) : priced K x (A+B) (P*Q) (fun u => f u * g u) := by
  refine ⟨hf.1.mul hg.1,fun m hm => ?_⟩
  have hn : (m : WithTop ℕ∞) ≤ K := by exact_mod_cast hm
  refine (norm_iteratedFDeriv_mul_le hf.1 hg.1 x hn).trans ?_
  rw [add_pow,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := hf.2 i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hm)
  have g' := hg.2 (m-i) ((Nat.sub_le _ _).trans hm)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (m.choose i))) g'
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans h))).trans_eq
    (by ring)

theorem priced.enlarge {f : E → ℂ} (hf : priced K x A P f) (ha : 0 ≤ A) (h : A ≤ B)
    (hp : 0 ≤ P) (hq : P ≤ Q) : priced K x B Q f := by
  refine ⟨hf.1,fun m hm => (hf.2 _ hm).trans ?_⟩
  exact mul_le_mul (pow_le_pow_left₀ ha h _) hq hp (pow_nonneg (ha.trans h) _)

theorem priced.value {f : E → ℂ} (hf : priced K x A P f) : ‖f x‖ ≤ P := by
  simpa [norm_iteratedFDeriv_zero] using hf.2 0 (Nat.zero_le _)

theorem priced.const (K : ℕ) (x : E) (ha : 0 ≤ A) (c : ℂ) :
    priced K x A ‖c‖ (fun _ => c) :=
  (constant K x c).enlarge le_rfl ha (norm_nonneg _) le_rfl

theorem priced.divide {f : E → ℂ} (hf : priced K x A P f) (c : ℂ) :
    priced K x A (P / ‖c‖) (fun w => f w / c) := by
  simpa only [div_eq_mul_inv,norm_inv,add_zero] using hf.mul (constant K x c⁻¹)

theorem priced.unit {f : E → ℂ} (ha : 0 ≤ A) {c : ℂ} (hf : priced K x A ‖c‖ f) :
    priced K x A 1 (fun w => f w / c) :=
  (hf.divide c).enlarge ha le_rfl (by positivity) (div_self_le_one _)

theorem priced.cancel {f : E → ℂ} {c : ℂ} (hf : priced K x A ‖c‖ f) : f x / c * c = f x := by
  by_cases e : c = 0
  · have h := hf.value
    rw [e,norm_zero] at h
    simp [norm_eq_zero.mp (le_antisymm h (norm_nonneg _))]
  exact div_mul_cancel₀ (f x) e

end
end XuGap.WickJets
#print axioms XuGap.WickJets.priced.mul
#print axioms XuGap.WickJets.priced.enlarge
#print axioms XuGap.WickJets.priced.value
#print axioms XuGap.WickJets.priced.const
#print axioms XuGap.WickJets.priced.divide
#print axioms XuGap.WickJets.priced.unit
#print axioms XuGap.WickJets.priced.cancel
