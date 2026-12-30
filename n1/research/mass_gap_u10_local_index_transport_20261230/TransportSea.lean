import XuGap.TransportLaw
import XuGap.WardImbalanceOccurrence

/-! The original positive sea after exact removal of the common plaquette constant. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.OriginalMeasure
variable {n : ℕ} [NeZero n]
open MeasureTheory XuGap.Measured.Sea XuGap.WardDefect

def remainingDensity (β c m : ℝ) (U : Config n) :=
  displayed β c U * (vacuum U m).re

def remainingTotal (n : ℕ) [NeZero n] (β c m : ℝ) :=
  ∫ U : Config n, remainingDensity β c m U ∂linkMeasure n

theorem split_density (β c m : ℝ) (U : Config n) :
    XuGap.Measured.Sea.density β m U = common n β * remainingDensity β c m U := by
  unfold XuGap.Measured.Sea.density remainingDensity
  rw [literal_product β c, mul_assoc]

theorem split_total (n : ℕ) [NeZero n] (β c m : ℝ) :
    total n β m = common n β * remainingTotal n β c m := by
  unfold total remainingTotal
  simp_rw [split_density β c]
  rw [integral_const_mul]

theorem same_weight (β c m : ℝ) (U : Config n) :
    weightAt β m U = remainingDensity β c m U / remainingTotal n β c m := by
  unfold weightAt
  rw [split_density β c, split_total n β c, mul_div_mul_left _ _ (common_pos n β).ne']

theorem same_sea (r : XuGap.ActualU1FiniteRegulator) (c m : ℝ) :
    law r m = (linkMeasure r.geometry.n).withDensity
      (fun U => ENNReal.ofReal (remainingDensity r.beta c m U /
        remainingTotal r.geometry.n r.beta c m)) := by
  unfold law probability
  simp_rw [same_weight r.beta c]

theorem positive_remaining (β c m : ℝ) (h : Even n) (hm : 0 < m) :
    0 < remainingTotal n β c m := by
  have ht := total_pos β m h hm
  rw [split_total n β c] at ht
  exact pos_of_mul_pos_right ht (common_pos n β).le

#print axioms XuGap.LocalIndex.remainingDensity
#print axioms XuGap.LocalIndex.remainingTotal
#print axioms XuGap.LocalIndex.split_density
#print axioms XuGap.LocalIndex.split_total
#print axioms XuGap.LocalIndex.same_weight
#print axioms XuGap.LocalIndex.same_sea
#print axioms XuGap.LocalIndex.positive_remaining

end XuGap.LocalIndex
end
