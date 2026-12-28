import D4Bridge.RateBlocks

/-! The comparison with the fixed fifth-order normalization is pointwise
in the scale. Its multiplier is never assumed uniformly bounded. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}

def rateFactor (d E : ℝ) : ℂ := ↑(E^(-d)) * (E:ℂ)^5

def rateTest {E : ℝ} (he : 0 < E) (d : ℝ) (f : SpaceTest) : SpaceTest :=
  rateFactor d E • fifthTest he f

theorem rate_local {E η : ℝ} (he : 0 < E) (d : ℝ) {f : SpaceTest} (hf : LocalTest η f) :
    LocalTest (η/E) (rateTest he d f) := by
  apply Set.Subset.trans _ (fifth_local he hf)
  apply closure_mono
  intro x hx
  intro hz
  apply hx
  change rateFactor d E * fifthTest he f x = 0
  rw [hz,mul_zero]

theorem rate_profile {E : ℝ} (he : 0 < E) (d : ℝ) (f : SpaceTest) (x : Momentum) :
    rateTest he d f x = (↑(E^(-d)) : ℂ) * actualScaleProfile E f x := by
  change rateFactor d E * fifthTest he f x = _
  rw [fifth_profile,rateFactor,Real.rpow_neg he.le (5:ℝ),
    show E^(5:ℝ) = E^(5:ℕ) by norm_cast]
  push_cast
  have hn : (E:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  field_simp
  ring

variable (S : JointSpectrum H) (e : ℕ → ℝ) (A : PointForm S.resolution.pieces) (d : ℝ)

theorem rate_fifth {i : ℕ} (hi : 0 < e i) (l m : ℕ) :
    rateArray S e A d l m i = rateFactor d (e i) • fifthArray S e A l m i := by
  rw [rateArray,fifthArray,smul_smul,rateFactor,inv_pow]
  push_cast
  have hn : (e i:ℂ) ≠ 0 := by exact_mod_cast hi.ne'
  rw [mul_assoc,mul_inv_cancel₀ (pow_ne_zero 5 hn),mul_one]

theorem rate_sample {i : ℕ} (hi : 0 < e i) (l m : ℕ) (f : SpaceTest) :
    sample S e (rateArray S e A d) f l m i =
      rateFactor d (e i) • sample S e (fifthArray S e A) f l m i := by
  rw [sample,sample,← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [rate_fifth S e A d hi,mul_smul_comm,smul_mul_assoc]
  exact smul_comm _ _ _

#print axioms XuGap.NativeSchwartz.rateFactor
#print axioms XuGap.NativeSchwartz.rateTest
#print axioms XuGap.NativeSchwartz.rate_local
#print axioms XuGap.NativeSchwartz.rate_profile
#print axioms XuGap.NativeSchwartz.rate_fifth
#print axioms XuGap.NativeSchwartz.rate_sample
end XuGap.NativeSchwartz
