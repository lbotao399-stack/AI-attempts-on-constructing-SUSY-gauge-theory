import XuGap.WardResolventMass

/-!
# The normalized probability is the original positive sea
-/

noncomputable section
open MeasureTheory
open XuGap.WardGram
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.Measured.Sea (probability total total_pos total_cast)
namespace XuGap.WardResolvent

variable {n : ℕ} [NeZero n] (β m t : ℝ)

def shifted (n : ℕ) [NeZero n] := probability n β (testMass m t)

theorem shifted_probability (e : Even n) (ht : 0 < t) :
    IsProbabilityMeasure (shifted β m t n) :=
  Measured.Sea.normalized _ _ e (testMass_pos _ ht)

theorem sea_marginal (e : Even n) (hm : 0 < m) (f : Config n → ℝ) :
    (∫ U, f U ∂probability n β m) =
      (∫ U, Measured.Sea.density β m U * f U ∂linkMeasure n) / total n β m := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Measured.Sea.marginal β m e hm, Complex.ofReal_div,
    ← integral_complex_ofReal,total_cast β m e]
  simp only [Complex.ofReal_mul,Measured.Sea.density_cast β m e]

theorem shift_total (e : Even n) :
    comparison β m 1 t n = factor (slotCount n) t * total n β (testMass m t) := by
  rw [comparison,total,← integral_const_mul]
  simp only [shift_density β _ m t e]

theorem shift_pos (e : Even n) (ht : 0 < t) :
    0 < comparison β m 1 t n := by
  rw [shift_total β m t e]
  exact mul_pos (factor_pos _ _) (total_pos β _ e (testMass_pos _ ht))

theorem sea_integral (e : Even n) (ht : 0 < t) (f : Config n → ℝ) :
    (∫ U, density β m 1 t U * f U ∂linkMeasure n) =
      comparison β m 1 t n * (∫ U, f U ∂shifted β m t n) := by
  rw [shifted,sea_marginal β _ e (testMass_pos m ht),shift_total β m t e,
    mul_assoc, mul_div_cancel₀ _ (total_pos β _ e (testMass_pos m ht)).ne',
    ← integral_const_mul]
  simp only [shift_density β _ m t e, mul_assoc]

#print axioms XuGap.WardResolvent.shifted
#print axioms XuGap.WardResolvent.shifted_probability
#print axioms XuGap.WardResolvent.sea_marginal
#print axioms XuGap.WardResolvent.shift_total
#print axioms XuGap.WardResolvent.shift_pos
#print axioms XuGap.WardResolvent.sea_integral

end XuGap.WardResolvent
