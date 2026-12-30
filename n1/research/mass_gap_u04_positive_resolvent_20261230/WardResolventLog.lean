import XuGap.WardResolventResponse
import XuGap.WardResolventMassJet
import XuGap.WardResolventDeficit

/-!
# The baseline is a derivative of the original log partition

No derivative of the selected bare gauge parameters is taken.
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.WardGram
open XuGap.Measured.Sea (total total_pos)
namespace XuGap.WardResolvent

variable {n : ℕ} [NeZero n] (β m t : ℝ)

theorem log_total (e : Even n) (ht : 0 < t) (x : ℝ) :
    Real.log (node β m t (Set.univ : Set (Config n)) x) =
      Real.log (factor (slotCount n) (scale t x)) +
        Real.log (total n β (testMass m (scale t x))) := by
  rw [node,localMass,Measure.restrict_univ]
  change Real.log (comparison β m 1 (scale t x) n) = _
  rw [shift_total _ _ _ e,Real.log_mul (factor_pos _ _).ne'
    (total_pos _ _ e (testMass_pos _ (scale_pos ht x))).ne']

theorem mean_deriv (e : Even n) (ht : 0 < t) :
    HasDerivAt (fun x => Real.log (total n β (testMass m (scale t x))))
      (center β m 1 t n - (slotCount n:ℝ)/4 * mix t) 0 := by
  letI := shifted_probability β m t e ht
  have hu : (shifted β m t n).real Set.univ = 1 := by simp [Measure.real]
  have h := log_node β m t e ht MeasurableSet.univ (by rw [hu];exact zero_lt_one)
  rw [average,hu,div_one,Measure.restrict_univ] at h
  have h₁ := h.sub (log_factor_deriv (slotCount n) t)
  simp_rw [log_total β m t e ht,add_sub_cancel_left] at h₁
  exact h₁

theorem baseline_deriv (e : Even n) (ht : 0 < t) :
    HasDerivAt (fun x => Real.log (total n β (path m t x)))
      (baseline β m t n) 0 := by
  have h : HasDerivAt (fun x => Real.log (total n β (testMass m (scale t x))))
      (center β m 1 t n - (slotCount n:ℝ)/4 * mix t) ((1+t^2)*0) := by
    rw [mul_zero]
    exact mean_deriv β m t e ht
  convert h.comp 0 ((hasDerivAt_id' (0:ℝ)).const_mul (1+t^2)) using 1
  rw [baseline,response,mix]
  field_simp
  ring

#print axioms XuGap.WardResolvent.log_total
#print axioms XuGap.WardResolvent.mean_deriv
#print axioms XuGap.WardResolvent.baseline_deriv

end XuGap.WardResolvent
