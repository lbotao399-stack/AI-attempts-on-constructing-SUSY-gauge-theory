import ChargeLimit.ThermalLog
import Mathlib.Analysis.Calculus.Taylor

/-! The exact second divided difference of a family, extended by half its second derivative. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

namespace Taylor
variable {X : Type} {f : ℝ → X → ℝ}

def first (f : ℝ → X → ℝ) (x : X) := _root_.deriv (fun t => f t x) 0

def second (f : ℝ → X → ℝ) (t : ℝ) (x : X) := iteratedDeriv 2 (fun u => f u x) t / 2

def rem (f : ℝ → X → ℝ) (t : ℝ) (x : X) :=
  if t = 0 then second f 0 x else (f t x - (f 0 x + t * first f x)) / t^2

lemma zero (f : ℝ → X → ℝ) (x : X) : rem f 0 x = second f 0 x := if_pos rfl

theorem exact_eq (f : ℝ → X → ℝ) (t : ℝ) (x : X) :
    f t x = f 0 x + t * first f x + t^2 * rem f t x := by
  by_cases ht : t = 0
  · simp [ht]
  rw [rem,if_neg ht,mul_div_cancel₀ _ (pow_ne_zero 2 ht)]
  ring

lemma first_order {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {t : ℝ} (ht : t ≠ 0) :
    taylorWithinEval g 1 (uIcc 0 t) 0 t = g 0 + t * _root_.deriv g 0 := by
  have he : iteratedDerivWithin 1 g (uIcc 0 t) 0 = iteratedDeriv 1 g 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht.symm)
      (hg.of_le (by norm_num)).contDiffAt left_mem_uIcc
  rw [taylorWithinEval_succ,taylor_within_zero_eval,he]
  norm_num

theorem intermediate (hf : ∀ x, ContDiff ℝ 2 (fun t => f t x)) (t : ℝ) (x : X) :
    ∃ s ∈ uIcc 0 t, rem f t x = second f s x := by
  by_cases ht : t = 0
  · subst t
    exact ⟨0,left_mem_uIcc,zero _ _⟩
  obtain ⟨s,hs,h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n:=1) (f:=fun t => f t x) (Ne.symm ht) (by norm_num; exact (hf x).contDiffOn)
  refine ⟨s,uIoo_subset_uIcc_self hs,?_⟩
  rw [first_order (hf x) ht] at h
  rw [rem,if_neg ht,first]
  rw [h,second]
  norm_num [Nat.factorial]
  field_simp

end Taylor

end ChargeLimit.Thermal
