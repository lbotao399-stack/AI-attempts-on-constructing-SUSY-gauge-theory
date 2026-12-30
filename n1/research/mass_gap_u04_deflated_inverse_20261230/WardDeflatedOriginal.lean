import XuGap.WardDeflatedExtension
import XuGap.WardDefectFar

/-!
# Two directions with a common original link denominator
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

def ranked (U : r.gaugeConfig) := rankValue (lifted m b U) 16

theorem ranked_cont (hm : 0 < m) : Continuous (ranked r m b) :=
  (rankValue_cont _).comp (lifted_continuous m hm b)

theorem ranked_int (hm : 0 < m) : Integrable (ranked r m b) (law r m) :=
  letI : IsProbabilityMeasure (law r m) := normalized _ _ r.geometry.even hm
  (ranked_cont _ _ _ hm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem ranked_upper (hm : 0 < m) (hu : m ≤ 1) :
    (∫ U, ranked r m b U ∂law r m) ≤ 47 * WardDefect.ratio r m 2 b := by
  rw [WardDefect.ratio,← mul_div_assoc]
  refine (compare_law r m 2 _ b hm (by decide) (ranked_int _ _ _ hm)
    (fun _ => rankValue_nn _ _) ?_).2
  intro U hg
  rw [ranked,on_gauge r.beta m hm hu b U hg,← zero_pressure r.beta U m hg (by decide : 0 < 2)]
  exact rank_upper _ (positive_level r.beta m hm hu U hg) _

theorem sea_zero (hm : 0 < m) (U : r.gaugeConfig) :
    Measured.Sea.density r.beta m U = WardGram.density r.beta m 2 0 U :=
  Complex.ofReal_injective ((density_cast _ _ r.geometry.even _).trans
    (zero_cast _ _ _ r.geometry.even hm.le (by decide : 0 < 2)).symm)

theorem ranked_lower (hm : 0 < m) (hu : m ≤ 1) :
    WardDefect.ratio r m 2 b ≤ ∫ U, ranked r m b U ∂law r m := by
  rw [marginal_real r m hm,WardDefect.ratio,mass]
  apply div_le_div_of_nonneg_right _ (total_pos _ _ r.geometry.even hm).le
  have ht : Continuous (fun U => Measured.Sea.density r.beta m U * ranked r m b U) := by
    simp_rw [sea_zero r m hm]
    exact (density_continuous _ _ _ _).mul (ranked_cont _ _ _ hm)
  letI := links_probability r.geometry.n
  apply integral_mono (envelope_integrable _ _ _ _ _ (by decide))
    (ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro U
  dsimp only
  rw [sea_zero r m hm,envelope,WardGram.density,mul_assoc]
  by_cases hg : gaugeDensity r.beta U = 0
  · simp [hg]
  rw [ranked,on_gauge _ _ hm hu b U hg,mul_comm (pressure _ _ _)]
  exact mul_le_mul_of_nonneg_left (rank_lower _ (positive_level _ _ hm hu _ hg) b _)
    (density_nonneg _ _)

#print axioms XuGap.WardDeflated.ranked
#print axioms XuGap.WardDeflated.ranked_cont
#print axioms XuGap.WardDeflated.ranked_int
#print axioms XuGap.WardDeflated.ranked_upper
#print axioms XuGap.WardDeflated.sea_zero
#print axioms XuGap.WardDeflated.ranked_lower

end XuGap.WardDeflated
