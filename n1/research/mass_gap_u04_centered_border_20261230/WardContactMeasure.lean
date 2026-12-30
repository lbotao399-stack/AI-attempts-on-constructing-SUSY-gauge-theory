import XuGap.WardContactFamily
import XuGap.ActualU1SourceWellDefinedU01
import XuGap.ActualU1AdmittedPolarityU01

/-!
# The original weighted link integral is well defined

Continuity on the support is not taken as a hypothesis. At the
admissibility wall the gauge density kills the undivided word.
-/

noncomputable section
open scoped BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFilledCenteredNative948
open XuGap.ActualU1SourceWellDefinedU01 XuGap.ActualU1AdmittedPolarityU01
namespace XuGap.WardContact

variable {n k : ℕ} [NeZero n] (β m : ℝ)

theorem fixed_continuous (P : Obs n) :
    Continuous (fun U => (gaugeDensity β U:ℂ) * LatticeGap.berezin U m P) := by
  simp only [LatticeGap.berezin,LinearMap.comp_apply,Finsupp.linearCombination_apply,
    Finsupp.sum,Finset.mul_sum]
  apply continuous_finset_sum
  intro l _
  simp only [smul_eq_mul]
  simp_rw [mul_left_comm (gaugeDensity β _:ℂ)]
  exact continuous_const.mul (actual_weighted_word_continuous β m _ _ continuous_const
    (actual_slack_admitted β))

theorem regular_continuous {F : Config n → Obs n} (h : Regular F) :
    Continuous (fun U => (gaugeDensity β U:ℂ) * LatticeGap.berezin U m (F U)) :=
  h (fun U => (gaugeDensity β U:ℂ) • LatticeGap.berezin U m) (fixed_continuous β m)

theorem regular_integrable {F : Config n → Obs n} (h : Regular F) :
    Integrable (fun U => (gaugeDensity β U:ℂ) * LatticeGap.berezin U m (F U))
      (linkMeasure n) := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  exact (regular_continuous β m h).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem centered_integrable (f : Config n → Fin k → NativeRow n) (hf : Continuous f) :
    Integrable (fun U => (gaugeDensity β U:ℂ) *
      LatticeGap.berezin U m (centered (List.ofFn (f U)))) (linkMeasure n) :=
  regular_integrable β m (regular_centered f hf)

#print axioms XuGap.WardContact.fixed_continuous
#print axioms XuGap.WardContact.regular_continuous
#print axioms XuGap.WardContact.regular_integrable
#print axioms XuGap.WardContact.centered_integrable

end XuGap.WardContact
