import XuGap.WardResolventRead

/-!
# Bounds on the unnormalized Haar integrals
-/

noncomputable section
open MeasureTheory
open XuGap.WardGram
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.WardResolvent

variable {n : ℕ} [NeZero n] (β m : ℝ) (j : ℕ) (t : ℝ)

def adjusted (U : Config n) :=
  density β m 1 t U * Real.exp (-reading m j t U)

def value (n : ℕ) [NeZero n] :=
  ∫ U : Config n, adjusted β m j t U ∂linkMeasure n

theorem adjusted_eq (U : Config n) :
    adjusted β m j t U = gaugeDensity β U * tilted (kernel U m) j t := by
  by_cases hu : gaugeDensity β U = 0
  · simp [adjusted,density,hu]
  rw [adjusted,reading_eq _ _ _ β U hu,density,mul_assoc,tilted]

theorem adjusted_integrable (ht : 0 < t) :
    Integrable (adjusted (n := n) β m j t) (linkMeasure n) := by
  letI := links_probability n
  have h : Continuous (adjusted (n := n) β m j t) :=
    (density_continuous _ _ _ _).mul (reading_cont _ _ _ ht).neg.rexp
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integrated (ht : 0 < t) :
    comparison β m (j+1) (shrink j * t) n ≤ value β m j t n ∧
    value β m j t n ≤ comparison β m (j+1) t n := by
  constructor
  · apply integral_mono (density_integrable _ _ _ _) (adjusted_integrable _ _ _ _ ht)
    intro U
    rw [adjusted_eq,density]
    exact mul_le_mul_of_nonneg_left (sandwich _ _ _ ht).1 (density_nonneg _ _)
  · apply integral_mono (adjusted_integrable _ _ _ _ ht) (density_integrable _ _ _ _)
    intro U
    rw [adjusted_eq,density]
    exact mul_le_mul_of_nonneg_left (sandwich _ _ _ ht).2 (density_nonneg _ _)

#print axioms XuGap.WardResolvent.adjusted
#print axioms XuGap.WardResolvent.value
#print axioms XuGap.WardResolvent.adjusted_eq
#print axioms XuGap.WardResolvent.adjusted_integrable
#print axioms XuGap.WardResolvent.integrated

end XuGap.WardResolvent
