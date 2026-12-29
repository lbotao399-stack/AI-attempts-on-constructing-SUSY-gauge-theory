import XuGap.RetainedLaw

/-!
# The original link marginal in an auxiliary history

An event may use the auxiliary choices. The vacuum projects to
the original measure at the same mass. Its probability is bounded
by the event norm and by the complete linear reading.
-/

noncomputable section
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {Ω : Type} [MeasurableSpace Ω] (r : XuGap.ActualU1FiniteRegulator)
    (μ : Measure Ω) {U : Ω → r.gaugeConfig} (hu : Measurable U)
    {m : ℝ} (h : 0 ≤ m) (h' : m ≤ 1)
include h h' hu

theorem void_project (hp : μ.map U = linkMeasure r.geometry.n)
    (S : Set r.gaugeConfig) (hs : MeasurableSet S) :
    (∫ w in U ⁻¹' S, positiveRead r m [] [] (U w) ∂μ) =
      ∫ V in S, massWeight r m V / normalizer r m ∂linkMeasure r.geometry.n := by
  rw [← hp,Measure.restrict_map hu hs,
    integral_map hu.aemeasurable ((density_continuous r m).div_const _).aestronglyMeasurable]
  simp only [no_slots r h h']

theorem void_integral (hp : μ.map U = linkMeasure r.geometry.n) :
    (∫ w, positiveRead r m [] [] (U w) ∂μ) = 1 := by
  have a := normalized r h h'
  rw [eventRead,setIntegral_univ,← hp,
    integral_map hu.aemeasurable (positive_continuous r m [] []).aestronglyMeasurable] at a
  exact a

omit hu in
theorem full_sandwich (l : List (Line r.geometry.n)) (V : r.gaugeConfig) :
    positiveRead r m [] [] V ≤ chargeWeight r m V * √(fullSquares (fieldKet V m) l 1) ∧
    chargeWeight r m V * √(fullSquares (fieldKet V m) l 1) ≤
      chargeWeight r m V * √(fullSquares (inserted V m) l 1) ∧
    chargeWeight r m V * √(fullSquares (inserted V m) l 1) ≤ positiveRead r m l [] V := by
  by_cases q : gaugeDensity r.beta V = 0
  · simp [positiveRead,chargeWeight,q]
  have hg := charge_sign r h h' V
  obtain ⟨a,b,c,_⟩ := retained_chain r.geometry.even q h h' l
  rw [positiveRead,positiveRead,complete_no_output _ _ _ r.geometry.even q]
  rw [vacuum_polynomial r.geometry.even q h h',Complex.ofReal_re] at a
  exact ⟨mul_le_mul_of_nonneg_left a hg,mul_le_mul_of_nonneg_left b hg,
    mul_le_mul_of_nonneg_left c hg⟩

#print axioms XuGap.OriginalMeasure.Occupied.Mass.void_project
#print axioms XuGap.OriginalMeasure.Occupied.Mass.void_integral
#print axioms XuGap.OriginalMeasure.Occupied.Mass.full_sandwich

end XuGap.OriginalMeasure.Occupied.Mass
