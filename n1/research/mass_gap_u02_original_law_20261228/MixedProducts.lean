import XuGap.MixedRows

/-!
# Integrable gauge multipliers and ordered words, including every flagged restriction
-/

noncomputable section
open MeasureTheory Matrix
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {k : ℕ} {r : ActualU1FiniteRegulator}
    {B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ} {s : r.gaugeConfig → ℂ}

def originalWeighted (r : ActualU1FiniteRegulator)
    (s : r.gaugeConfig → ℂ) (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ)
    (U : r.gaugeConfig) : ℂ := s U * originalProduct r U (B U)

theorem originalWeighted_continuous (hs : onOriginal r s) (hB : onOriginal r B) :
    Continuous (originalWeighted r s B) := by
  obtain ⟨A,hA,eA⟩ := hB
  obtain ⟨a,ha,ea⟩ := hs
  have he : originalWeighted r s B = originalWeighted r a A := by
    funext U
    by_cases h : originalActive r U
    · rw [originalWeighted,originalWeighted,eA U h,ea U h]
    unfold originalActive at h
    simp [originalWeighted,originalProduct,not_ne_iff.mp h]
  rw [he]
  exact ha.mul (ActualU1SourceWellDefinedU01.actual_weighted_word_continuous r.beta masslessTuning
    k A hA (fun U h => ActualU1AdmittedPolarityU01.actual_slack_admitted r.beta U h))

theorem originalWeighted_integrable (μ : Measure r.gaugeConfig) [IsFiniteMeasure μ]
    (hs : onOriginal r s) (hB : onOriginal r B) :
    Integrable (originalWeighted r s B) μ :=
  (originalWeighted_continuous hs hB).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def mixedRead (r : ActualU1FiniteRegulator) (F : FlagRule r.gaugeConfig)
    {j : ℕ} (b : Fin j → Bool) (A : Set r.gaugeConfig)
    (s : r.gaugeConfig → ℂ) (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ) : ℂ :=
  (∫ U in A, flagWeight F j b U • originalWeighted r s B U ∂linkMeasure r.geometry.n) /
    actualU1VacuumDenominator r

theorem mixedRead_original (r : ActualU1FiniteRegulator) (F : FlagRule r.gaugeConfig)
    {j : ℕ} (b : Fin j → Bool) (l : ℕ) (q : ActualU1FiniteSourceRequest r) :
    mixedRead r F b (originalSector r l) (fun _ => 1) q.rows = originalFlagRead r F q l b := by
  simp [mixedRead,originalWeighted,originalFlagRead]

theorem mixedRead_integrable (F : FlagRule r.gaugeConfig)
    {j : ℕ} (b : Fin j → Bool) (A : Set r.gaugeConfig)
    (hs : onOriginal r s) (hB : onOriginal r B) :
    Integrable (fun U => flagWeight F j b U • originalWeighted r s B U)
      ((linkMeasure r.geometry.n).restrict A) := by
  haveI : IsFiniteMeasure (linkMeasure r.geometry.n) := by unfold linkMeasure; infer_instance
  exact flagWeight_integrable F j b (originalWeighted_integrable _ hs hB)

end XuGap

#print axioms XuGap.originalWeighted_continuous
#print axioms XuGap.originalWeighted_integrable
#print axioms XuGap.mixedRead_original
#print axioms XuGap.mixedRead_integrable
