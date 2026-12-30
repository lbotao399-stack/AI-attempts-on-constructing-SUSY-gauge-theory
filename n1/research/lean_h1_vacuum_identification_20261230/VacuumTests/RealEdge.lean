import XuGap.PositiveBoundary
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniqueness for the derivative of an upper half-plane primitive from its real boundary on an open interval. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical
namespace XuGap.VacuumTests

set_option maxHeartbeats 600000


variable {f : ℂ → ℂ} {g : ℂ → ℂ}

theorem real_deriv {x : ℝ} {v : ℂ} (h : HasDerivWithinAt f v upperEdge x) :
    HasDerivAt (fun t : ℝ => f t) v x := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] x) (𝓝[upperEdge \ {(x:ℂ)}] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact ⟨show 0 ≤ (t:ℂ).im from le_rfl,fun he => ht (Complex.ofReal_injective he)⟩
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((hasDerivWithinAt_iff_tendsto_slope.mp h).comp ht).congr' ?_
  filter_upwards with y
  simp [Function.comp_def,slope_def_module,Complex.real_smul]

theorem edge_recovery {r : ℝ} (hr : 0 < r)
    (hd : ∀ z ∈ upperEdge, HasDerivWithinAt f (g z) upperEdge z)
    (hz : ∀ t : ℝ, |t| < r → g t = 0) (t : ℝ) : g t = 0 := by
  have h (x : ℝ) : HasDerivAt (fun y : ℝ => f y) (g x) x :=
    real_deriv (hd _ (by simp [upperEdge]))
  have eq (x : ℝ) : f x - f 0 = 0 := by
    refine one_sided_unique (f := fun w => f w - f 0)
      (fun z h => ((hd z h).sub_const _).differentiableWithinAt) hr ?_ x
    intro y hy
    have e := (convex_Ioo (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun a : ℝ => f a) (fun a _ => (h a).hasDerivWithinAt)
      (C := 0) (fun a ha => by rw [hz a (abs_lt.mpr ha),norm_zero])
      (show (0:ℝ) ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr hr,hr⟩) (abs_lt.mp hy)
    simpa using e
  exact (h t).unique ((hasDerivAt_const t (f 0)).congr_of_eventuallyEq
    (Eventually.of_forall (fun y => sub_eq_zero.mp (eq y))))

#print axioms XuGap.VacuumTests.real_deriv
#print axioms XuGap.VacuumTests.edge_recovery

end XuGap.VacuumTests
