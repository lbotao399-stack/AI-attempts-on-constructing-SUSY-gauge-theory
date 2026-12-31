import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Positivity

/-! A uniform geometric bound for the divided derivatives
gives convergence of the actual Taylor sums on both sides. -/
noncomputable section
open Filter Set
open scoped Topology ContDiff NNReal ENNReal
namespace ChargeLimit.Heat.Jets
variable {f : ℝ → ℝ} {x h A M : ℝ} {n k : ℕ}

def Bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (A M : ℝ) : Prop :=
  ∀ n t, ‖iteratedDeriv n f t‖ / (n.factorial : ℝ) ≤ M * A^n

def series (f : ℝ → ℝ) (x : ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  .ofScalars ℝ (fun n => iteratedDeriv n f x / (n.factorial : ℝ))

lemma taylor_value (hf : ContDiff ℝ ∞ f) (n : ℕ) (x h : ℝ) :
    taylorWithinEval f n (uIcc x (x+h)) x (x+h) =
      ∑ k ∈ Finset.range (n+1), series f x k (fun _ => h) := by
  by_cases he : x = x+h
  · have hh : h = 0 := by simpa using he.symm
    subst h
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos n))]
    · simp [series]
    · intro k _ hk
      simp [series,zero_pow hk]
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc he)
    (contDiff_infty.mp hf k).contDiffAt left_mem_uIcc,series,
    FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,smul_eq_mul]
  ring

lemma remainder (hf : ContDiff ℝ ∞ f) (hb : Bound f A M) (n : ℕ) (x h : ℝ) :
    ‖f (x+h) - ∑ k ∈ Finset.range (n+1), series f x k (fun _ => h)‖ ≤
      M * (A*|h|)^(n+1) := by
  rw [← taylor_value hf]
  by_cases he : x = x+h
  · have hh : h = 0 := by simpa using he.symm
    simp [hh]
  have hc : ContDiff ℝ ((n : ℕ∞ω)+1) f := by
    simpa using contDiff_infty.mp hf (n+1)
  obtain ⟨z,_,hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv he hc.contDiffOn
  rw [hz,add_sub_cancel_left,norm_div,norm_mul,norm_pow,Real.norm_eq_abs h,
    Real.norm_of_nonneg (Nat.cast_nonneg _),mul_pow A,← mul_assoc,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (hb _ _) (pow_nonneg (abs_nonneg _) _)

end ChargeLimit.Heat.Jets
