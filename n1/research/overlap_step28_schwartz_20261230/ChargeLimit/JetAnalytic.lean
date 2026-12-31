import ChargeLimit.JetSeries
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic

/-! Complex-valued entries are real analytic. Vanishing of
all the real derivatives at one point then suffices globally. -/
noncomputable section
open Filter Set
open scoped Topology ContDiff NNReal ENNReal
namespace ChargeLimit.Heat.Jets
variable {f : ℝ → ℂ} {x h A M : ℝ} {n k : ℕ}

open Complex

lemma read_derivative (hf : ContDiff ℝ ∞ f) (u : ℂ →L[ℝ] ℝ) (n : ℕ) :
    iteratedDeriv n (u ∘ f) = u ∘ iteratedDeriv n f := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ContDiff ℝ ((n : ℕ∞ω)+1) f := by simpa using contDiff_infty.mp hf (n+1)
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    ext1 x
    exact (u.hasFDerivAt.comp_hasDerivAt x
      ((h.differentiable_iteratedDeriv' n) x).hasDerivAt).deriv

lemma read_analytic (hf : ContDiff ℝ ∞ f) (hb : Bound f A M) (ha : 0 < A)
    (u : ℂ →L[ℝ] ℝ) (hu : ∀ z, |u z| ≤ ‖z‖) (x : ℝ) :
    AnalyticAt ℝ (ofRealCLM ∘ u ∘ f) x := by
  refine (ofRealCLM.analyticAt _).comp (real_analytic (M := M) (u.contDiff.comp hf) ?_ ha x)
  intro n t
  rw [read_derivative hf,Function.comp_apply,Real.norm_eq_abs]
  exact (div_le_div_of_nonneg_right (hu _) (Nat.cast_nonneg _)).trans (hb n t)

theorem analytic (hf : ContDiff ℝ ∞ f) (hb : Bound f A M) (ha : 0 < A) (x : ℝ) :
    AnalyticAt ℝ f x := by
  have hu := read_analytic hf hb ha reCLM abs_re_le_norm x
  have hv := read_analytic hf hb ha imCLM abs_im_le_norm x
  have he := hu.fun_add (hv.fun_mul (analyticAt_const (v := I)))
  simpa only [Function.comp_apply,ofRealCLM_apply,reCLM_apply,imCLM_apply,re_add_im] using he

theorem identity (hf : ∀ t, AnalyticAt ℝ f t) (hd : ∀ n, iteratedDeriv n f x = 0)
    (y : ℝ) : f y = 0 := by
  have ht : analyticOrderAt f x = ⊤ := ENat.eq_top_iff_forall_ge.mpr fun n =>
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf x)).mpr (fun i _ => hd i)
  have hu : AnalyticOnNhd ℝ f univ := fun t _ => hf t
  exact hu.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ x)
    (analyticOrderAt_eq_top.mp ht) (mem_univ y)

end ChargeLimit.Heat.Jets
