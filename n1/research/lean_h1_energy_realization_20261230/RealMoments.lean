import RealSmoothClaim
import RealCalibration
import RealWindow

/-!
# Smoothness is exactly finiteness of every quadratic moment of the recorded bands
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

open Ward Energy Physical XuGap
variable {T : Theory}

theorem bin_measurable (j : ℕ) : MeasurableSet (bin j) := by
  by_cases h : j = 0
  · simpa only [bin,h,true_or, true_and, Nat.cast_zero,zero_add,Iic,eq_self] using (measurableSet_Iic (a := (1:ℝ)))
  simpa [bin,h,Ioc] using (measurableSet_Ioc (a := (j:ℝ)) (b := (j:ℝ)+1))

theorem bin_norm (M : Model T) (x : T.H) (j : ℕ) :
    ‖M.J.resolution.band j x‖^2 = (marginal M.toBase x (bin j)).toReal := by
  rw [← window_norm _ _ (bin_measurable j)]
  have e : sliceSymbol j = window (bin j) := by
    funext p
    by_cases h : (j = 0 ∨ (j:ℝ) < p.1) ∧ p.1 ≤ (j:ℝ)+1 <;>
      simp only [sliceSymbol,window,bin,mem_setOf_eq,h,if_true,if_false]
  change ‖M.J.read (sliceSymbol j) x‖^2 = _
  rw [e]
  rfl

theorem smooth : Smooth := by
  intro T h x ν w
  obtain ⟨M⟩ := model_exists h
  rw [unique w (represents M.toBase x),← M.smooth,M.J.resolution.smooth_iff]
  unfold UnitResolution.FiniteMoments Moments
  simp only [mul_pow,bin_norm M x]

#print axioms GoT.Realization.bin_measurable
#print axioms GoT.Realization.bin_norm
#print axioms GoT.Realization.smooth
end GoT.Realization
