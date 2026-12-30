import XuGap.WardResolventTangent
import XuGap.WardResolventRead

/-!
# No modified measure in the response test
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.WardGram
namespace XuGap.WardResolvent

variable {n : ℕ} [NeZero n] (β m t : ℝ)

def force (U : Config n) :=
  response (slotCount n) t (reading m 1 t U)

def natural (U : Config n) :=
  Measured.Sea.density β (testMass m t) U * Real.exp (-force m t U)

def nativeIntegral (n : ℕ) [NeZero n] :=
  ∫ U : Config n, natural β m t U ∂linkMeasure n

theorem force_cont (ht : 0 < t) : Continuous (force (n := n) m t) :=
  (continuous_const.mul (reading_cont _ _ _ ht)).sub continuous_const

theorem natural_integrable (e : Even n) (ht : 0 < t) :
    Integrable (natural (n := n) β m t) (linkMeasure n) := by
  letI := links_probability n
  have h : Continuous (natural (n := n) β m t) :=
    (Measured.Sea.density_continuous β _ e).mul (force_cont m t ht).neg.rexp
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem natural_eq (e : Even n) (U : Config n) :
    natural β m t U = gaugeDensity β U * tangent (kernel U m) t := by
  by_cases hu : gaugeDensity β U = 0
  · simp [natural,Measured.Sea.density,hu]
  rw [natural,force,reading_eq m 1 t β U hu,tangent,ordinary,Fintype.card_fin,
    ← mul_assoc,← mul_div_assoc, ← density,shift_density β U _ _ e,
    mul_div_cancel_left₀ _ (factor_pos _ _).ne']

theorem natural_bounds (e : Even n) (hm : 0 ≤ m) (hm' : m ≤ 1) (ht : 0 < t) :
    comparison β m 2 (bottom 1 t) n ≤ cost (slotCount n) t * nativeIntegral β m t n ∧
      nativeIntegral β m t n ≤ comparison β m 2 (top t) n := by
  have q (U : Config n) : density β m 2 (bottom 1 t) U ≤
        cost (slotCount n) t * natural β m t U ∧
      natural β m t U ≤ density β m 2 (top t) U := by
    rw [natural_eq _ _ _ e,density,density,mul_left_comm (cost _ _)]
    by_cases hu : gaugeDensity β U = 0
    · simp [hu]
    have h := tangent_bounds (kernel U m) t ht (physical_cap β U m hu hm hm')
    rw [Fintype.card_fin] at h
    exact ⟨mul_le_mul_of_nonneg_left h.1 (density_nonneg _ _),
      mul_le_mul_of_nonneg_left h.2 (density_nonneg _ _)⟩
  rw [nativeIntegral,← integral_const_mul]
  have h := natural_integrable β m t e ht
  exact ⟨integral_mono (density_integrable _ _ _ _) (h.const_mul _) (fun U => (q U).1),
    integral_mono h (density_integrable _ _ _ _) (fun U => (q U).2)⟩

#print axioms XuGap.WardResolvent.force
#print axioms XuGap.WardResolvent.natural
#print axioms XuGap.WardResolvent.nativeIntegral
#print axioms XuGap.WardResolvent.force_cont
#print axioms XuGap.WardResolvent.natural_integrable
#print axioms XuGap.WardResolvent.natural_eq
#print axioms XuGap.WardResolvent.natural_bounds

end XuGap.WardResolvent
