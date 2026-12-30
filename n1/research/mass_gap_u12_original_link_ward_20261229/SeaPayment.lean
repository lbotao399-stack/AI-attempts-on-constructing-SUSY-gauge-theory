import XuGap.SeaChange
import XuGap.SeaDensity
import XuGap.SeaPairRead

/-!
# Return the changed-line moment to the same undivided history integral

For a difference of definite chirality the rapid moment condition
can be tested on one signed pair of the original fermion source.
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] {I Ω : Type} [MeasurableSpace Ω]
    (S : Experiment n I Ω) (i : I) (c : Ω → Line n)

def Experiment.pairRaw (z : Ω) :=
  fieldKet (S.D.link z) S.m (pairedBra [c z])

def Experiment.pairMean :=
  (∫ z, (gaugeDensity S.β (S.D.link z):ℂ) * S.pairRaw c z ∂S.D.base) /
    denominator (n := n) S.β S.m

variable (hc : ∀ z, S.diff i z = (c z).row)
include hc

theorem Experiment.pair_eq (z : Ω) (hz : gaugeDensity S.β (S.D.link z) ≠ 0) :
    S.pairRaw c z =
      vacuum (S.D.link z) S.m * ((1-(S.m:ℂ)) * (S.payment i z:ℂ)) := by
  rw [S.paid i c hc z]
  exact original_paid (S.D.link z) hz S.pos (c z)

theorem Experiment.pair_mean :
    S.pairMean c = (1-(S.m:ℂ)) * (S.average i:ℂ) := by
  rw [pairMean,average,← integral_complex_ofReal,← integral_const_mul]
  exact S.D.original S.β S.m S.even S.pos _ _ (S.pair_eq i c hc)

theorem Experiment.mean_control (hm : S.m ≤ 1/2) :
    S.average i ≤ 2 * ‖S.pairMean c‖ := by
  rw [S.pair_mean i c hc,← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ 1-S.m),abs_of_nonneg (S.average_nonneg i)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (S.average_nonneg i)]

theorem Experiment.pair_integrable {p : Sizes} (h : S.Prepared p) :
    Integrable (fun z => (gaugeDensity S.β (S.D.link z):ℂ) * S.pairRaw c z) S.D.base := by
  apply (S.D.integrable_iff S.β S.m S.even S.pos _ _ (S.pair_eq i c hc)).mp
  exact (h.payment_int i).ofReal.const_mul _

#print axioms XuGap.Measured.Sea.Experiment.pairRaw
#print axioms XuGap.Measured.Sea.Experiment.pairMean
#print axioms XuGap.Measured.Sea.Experiment.pair_eq
#print axioms XuGap.Measured.Sea.Experiment.pair_mean
#print axioms XuGap.Measured.Sea.Experiment.mean_control
#print axioms XuGap.Measured.Sea.Experiment.pair_integrable

end XuGap.Measured.Sea
