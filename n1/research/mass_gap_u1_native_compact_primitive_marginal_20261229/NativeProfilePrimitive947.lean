import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic

open MeasureTheory Set
open scoped Interval ContDiff

namespace XuGap.NativeProfilePrimitive947

noncomputable def primitive (a : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in a..x, f t

theorem primitive_hasDerivAt (a x : ℝ) (f : ℝ → ℂ) (hf : Continuous f) :
    HasDerivAt (primitive a f) (f x) x := by
  exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a x)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem primitive_smooth (a : ℝ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (primitive a f) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (primitive_hasDerivAt a x f hf.continuous).differentiableAt, ?_⟩
  have h : deriv (primitive a f) = f := funext fun x =>
    (primitive_hasDerivAt a x f hf.continuous).deriv
  rw [h]
  exact hf

theorem primitive_zero_left (a x : ℝ) (f : ℝ → ℂ)
    (hf : ∀ t ≤ a, f t = 0) (hx : x ≤ a) : primitive a f x = 0 := by
  change (∫ t in a..x, f t) = 0
  calc
    (∫ t in a..x, f t) = ∫ t in a..x, (0 : ℂ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_ge hx] at ht
      exact hf t ht.2
    _ = 0 := by simp

theorem primitive_zero_right (a b x : ℝ) (f : ℝ → ℂ)
    (hc : Continuous f) (hf : ∀ t ≥ b, f t = 0)
    (hzero : (∫ t in a..b, f t) = 0) (hx : b ≤ x) :
    primitive a f x = 0 := by
  have hz : (∫ t in b..x, f t) = 0 := by
    calc
      (∫ t in b..x, f t) = ∫ t in b..x, (0 : ℂ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hx] at ht
        exact hf t ht.1
      _ = 0 := by simp
  change (∫ t in a..x, f t) = 0
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a b) (hc.intervalIntegrable b x), hzero, hz, add_zero]

theorem primitive_tsupport (a b : ℝ) (f : ℝ → ℂ)
    (hc : Continuous f) (hleft : ∀ t ≤ a, f t = 0)
    (hright : ∀ t ≥ b, f t = 0)
    (hzero : (∫ t in a..b, f t) = 0) :
    tsupport (primitive a f) ⊆ Icc a b := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  change primitive a f x ≠ 0 at hx
  refine ⟨le_of_not_gt (fun h => hx (primitive_zero_left a x f hleft h.le)), ?_⟩
  exact le_of_not_gt (fun h => hx (primitive_zero_right a b x f hc hright hzero h.le))

end XuGap.NativeProfilePrimitive947

#print axioms XuGap.NativeProfilePrimitive947.primitive_hasDerivAt
#print axioms XuGap.NativeProfilePrimitive947.primitive_smooth
#print axioms XuGap.NativeProfilePrimitive947.primitive_zero_left
#print axioms XuGap.NativeProfilePrimitive947.primitive_zero_right

#print axioms XuGap.NativeProfilePrimitive947.primitive_tsupport
