import XuGap.WardResolventCenter

/-!
# Centering by the physical mean

The exponential price is at least one. The entire deterministic
normalization is kept, including in the reverse estimate.
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.WardGram
namespace XuGap.WardResolvent

variable {n : ℕ} [NeZero n] (β m : ℝ) (j : ℕ) (t : ℝ)

theorem integrable_read (e : Even n) (ht : 0 < t) :
    Integrable (reading m j t) (shifted β m t n) := by
  letI := shifted_probability β m t e ht
  exact (reading_cont _ _ _ ht).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem integrable_fluctuation (e : Even n) (ht : 0 < t) (c : ℝ) :
    Integrable (fun U => Real.exp (c - reading m j t U)) (shifted β m t n) := by
  letI := shifted_probability β m t e ht
  exact (continuous_const.sub (reading_cont _ _ _ ht)).rexp.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem centered_ge (e : Even n) (ht : 0 < t) :
    1 ≤ fluctuation β m j t (center β m j t n) n := by
  letI := shifted_probability β m t e ht
  let c := center β m j t n
  have hi : Integrable (fun U => c - reading m j t U) (shifted β m t n) :=
    (integrable_const c).sub (integrable_read β m j t e ht)
  have h : (∫ U, c - reading m j t U + 1 ∂shifted β m t n) ≤
      fluctuation β m j t c n := by
    exact integral_mono (hi.add (integrable_const (1:ℝ)))
      (integrable_fluctuation β m j t e ht c) (fun U => Real.add_one_le_exp _)
  rw [integral_add hi (integrable_const _), integral_sub (integrable_const _)
    (integrable_read _ _ _ _ e ht)] at h
  simpa only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,center,c,sub_self, zero_add] using h

theorem center_le (e : Even n) (ht : 0 < t) :
    prefactor β m t (center β m j t n) n ≤ comparison β m (j+1) t n :=
  (le_mul_of_one_le_right (prefactor_pos _ _ _ e ht _).le
    (centered_ge β m j t e ht)).trans (two_sided _ _ _ _ e ht _).2

#print axioms XuGap.WardResolvent.integrable_read
#print axioms XuGap.WardResolvent.integrable_fluctuation
#print axioms XuGap.WardResolvent.centered_ge
#print axioms XuGap.WardResolvent.center_le

end XuGap.WardResolvent
