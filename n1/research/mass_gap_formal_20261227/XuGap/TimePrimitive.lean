import XuGap.StressWindow

/-!
# The difference of normalized compact time profiles has a compact primitive
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
variable {h : ℝ → ℝ} {r R : ℝ}


def timePrimitive (R : ℝ) (h : ℝ → ℝ) (t : ℝ) := ∫ s in (-R-1)..t, h s

theorem timePrimitive_deriv (hh : ContDiff ℝ ∞ h) (R t : ℝ) :
    HasDerivAt (timePrimitive R h) (h t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (hh.continuous.intervalIntegrable _ _) hh.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    hh.continuous.continuousAt

theorem timePrimitive_smooth (hh : ContDiff ℝ ∞ h) (R : ℝ) :
    ContDiff ℝ ∞ (timePrimitive R h) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (timePrimitive_deriv hh R t).differentiableAt,?_⟩
  rwa [show deriv (timePrimitive R h) = h from funext fun t => (timePrimitive_deriv hh R t).deriv]

theorem timePrimitive_vanish (hs : ∀ s, R < |s| → h s = 0) (hm : (∫ s, h s) = 0)
    (t : ℝ) (ht : R < |t|) : timePrimitive R h t = 0 := by
  unfold timePrimitive
  rcases lt_abs.mp ht with h₁|h₂
  · refine (intervalIntegral.integral_eq_integral_of_support_subset ?_).trans hm
    intro s hx
    have e : |s| ≤ R := le_of_not_gt fun he => hx (hs s he)
    obtain ⟨ha,hb⟩ := abs_le.mp e
    exact ⟨by linarith,by linarith⟩
  · have hz : EqOn h (fun _ => 0) (uIcc (-R-1) t) := by
      intro s hx
      exact hs s (lt_abs.mpr (.inr (by
        have hu : s ≤ max (-R-1) t := hx.2
        linarith [lt_of_le_of_lt hu (max_lt (by linarith : -R-1 < -R) (by linarith))])))
    rw [intervalIntegral.integral_congr hz,intervalIntegral.integral_zero]

#print axioms XuGap.timePrimitive_deriv
#print axioms XuGap.timePrimitive_smooth
#print axioms XuGap.timePrimitive_vanish

end XuGap
