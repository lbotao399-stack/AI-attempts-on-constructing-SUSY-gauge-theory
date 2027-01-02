import WilsonMoment.Increasing

/-! The square of the partition multiplied by the third power of its parameter increases. This gives an explicit one-link ratio at every pair of positive parameters. -/
namespace XuGap.WilsonMoment
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord chord_sq physicalUnitNorm)
open ActualNativeQuaternionChord851 (relativeTraceDot)
open ActualRepairCompactAngle851 (unitQuat unitQuat_fund quat)
open BlockNoise (weight normalizer weight_cont)
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator
variable (t : ℝ)

def scaled := t^3 * (normalizer t 1)^2

theorem scaled_derivative :
    HasDerivAt scaled (t^2 * normalizer t 1 * remainder t) t := by
  have a := ((hasDerivAt_id' t).pow 3).mul ((change t).pow 2)
  convert a using 1
  all_goals try rfl
  norm_num [remainder]
  ring

theorem scaled_monotone : MonotoneOn scaled (Set.Ici 0) := by
  apply increase (continuous_iff_continuousAt.mpr (fun x => (scaled_derivative x).continuousAt))
  intro x hx
  refine ⟨_,?_,scaled_derivative x⟩
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (BlockNoise.positive x 1).le)
    (strict x hx.le).le

theorem ratio_sq {s : ℝ} (hs : 0 < s) (h : s ≤ t) :
    (normalizer s 1 / normalizer t 1)^2 ≤ (t/s)^3 := by
  have a := scaled_monotone hs.le (hs.le.trans h) h
  rw [div_pow,div_pow,div_le_div_iff₀ (pow_pos (BlockNoise.positive _ _) _) (pow_pos hs _),
    mul_comm]
  exact a

theorem ratio {s : ℝ} (hs : 0 < s) (h : s ≤ t) :
    normalizer s 1 / normalizer t 1 ≤ Real.sqrt ((t/s)^3) := by
  apply Real.le_sqrt_of_sq_le
  exact ratio_sq t hs h

theorem ratio_half (ht : 0 < t) :
    normalizer (t/2) 1 / normalizer t 1 ≤ Real.sqrt 8 := by
  have h := ratio t (s:=t/2) (by positivity) (by linarith)
  rwa [show t/(t/2)=2 by field_simp,show (2:ℝ)^3=8 by norm_num] at h

theorem coefficient (κ : ℝ) : normalizer t κ = normalizer (t*κ) 1 := by
  simp [normalizer,weight]

end
end XuGap.WilsonMoment
#print axioms XuGap.WilsonMoment.scaled
#print axioms XuGap.WilsonMoment.scaled_derivative
#print axioms XuGap.WilsonMoment.scaled_monotone
#print axioms XuGap.WilsonMoment.ratio_sq
#print axioms XuGap.WilsonMoment.ratio
#print axioms XuGap.WilsonMoment.ratio_half
#print axioms XuGap.WilsonMoment.coefficient
