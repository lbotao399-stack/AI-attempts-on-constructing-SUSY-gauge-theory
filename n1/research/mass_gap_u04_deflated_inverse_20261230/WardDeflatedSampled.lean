import XuGap.WardDeflatedContinuity
import XuGap.WardDeflatedOriginal

/-!
# Equivalence on the unmodified positive-mass sea, with no change of spectral radius
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

attribute [local instance] slot_nonzero

variable (r : XuGap.ActualU1FiniteRegulator) (m b : ℝ)

def sampled (U : r.gaugeConfig) := expected (lifted m b U) 16

def pathMean := ∫ U, sampled r m b U ∂law r m

theorem sampled_cont (hm : 0 < m) : Continuous (sampled r m b) :=
  (expected_cont _).comp (lifted_continuous m hm b)

theorem sampled_int (hm : 0 < m) : Integrable (sampled r m b) (law r m) :=
  letI : IsProbabilityMeasure (law r m) := normalized _ _ r.geometry.even hm
  (sampled_cont _ _ _ hm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem rank_to_sample (hm : 0 < m) :
    (∫ U, ranked r m b U ∂law r m) ≤ pathMean r m b :=
  integral_mono (ranked_int _ _ _ hm) (sampled_int _ _ _ hm) (fun _ => expected_lower _ _)

theorem sample_lower (hm : 0 < m) (hu : m ≤ 1) :
    WardDefect.ratio r m 2 b ≤ pathMean r m b :=
  (ranked_lower r m b hm hu).trans (rank_to_sample _ _ _ hm)

theorem sample_upper (hm : 0 < m) (hu : m ≤ 1) :
    pathMean r m b ≤ 47 * WardDefect.ratio r m 2 b := by
  rw [pathMean,WardDefect.ratio,← mul_div_assoc]
  refine (compare_law r m 2 _ b hm (by decide) (sampled_int _ _ _ hm)
    (fun _ => expected_nn _ _) ?_).2
  intro U hg
  rw [sampled,on_gauge r.beta m hm hu b U hg,← zero_pressure r.beta U m hg (by decide : 0 < 2)]
  have ha := positive_level r.beta m hm hu U hg
  apply point_upper _ ha _ _ (by norm_num)
  apply degree_sixteen (through_nn _ (slots_nn _ _) _)
  rw [← through_inverse _ ha]
  exact expected_upper _ _

#print axioms XuGap.WardDeflated.sampled
#print axioms XuGap.WardDeflated.pathMean
#print axioms XuGap.WardDeflated.sampled_cont
#print axioms XuGap.WardDeflated.sampled_int
#print axioms XuGap.WardDeflated.rank_to_sample
#print axioms XuGap.WardDeflated.sample_lower
#print axioms XuGap.WardDeflated.sample_upper

end XuGap.WardDeflated
