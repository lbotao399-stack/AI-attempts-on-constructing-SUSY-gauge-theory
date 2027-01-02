import WilsonMoment.Identity

/-! Differentiate the one-bond Haar partition in the original coefficient. Both derivatives are moments of the same Wilson weight, with the minus sign on the first derivative. -/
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

def drift (u : SU2) := weight t 1 u * (axis u - 1)
def acceleration (u : SU2) := drift t u * (axis u - 1)

def slope := ∫ u, drift t u ∂gaugeHaar
def bend := ∫ u, acceleration t u ∂gaugeHaar

theorem drift_cont : Continuous (Function.uncurry drift) :=
  continuous_density.mul ((cont_axis.comp continuous_snd).sub continuous_const)

theorem acceleration_cont : Continuous (Function.uncurry acceleration) :=
  drift_cont.mul ((cont_axis.comp continuous_snd).sub continuous_const)

theorem point (u : SU2) : HasDerivAt (fun s => weight s 1 u) (drift t u) t := by
  simp_rw [drift,density]
  simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (axis u - 1)).exp

theorem change : HasDerivAt (fun s => normalizer s 1) (slope t) t :=
  exchange t (f:=fun s => weight s 1) (fun s => weight_cont s 1) drift_cont
    (fun u s => point s u)

theorem change_twice : HasDerivAt slope (bend t) t :=
  exchange t (f:=drift) (section_cont drift_cont) acceleration_cont
    (fun u s => (point s u).mul_const (axis u - 1))

theorem decreasing : slope t ≤ 0 := by
  refine integral_nonpos (fun u => ?_)
  have h : axis u - 1 ≤ 0 := by linarith only [action u,sq_nonneg (chord u)]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h

end
end XuGap.WilsonMoment
#print axioms XuGap.WilsonMoment.drift
#print axioms XuGap.WilsonMoment.acceleration
#print axioms XuGap.WilsonMoment.slope
#print axioms XuGap.WilsonMoment.bend
#print axioms XuGap.WilsonMoment.drift_cont
#print axioms XuGap.WilsonMoment.acceleration_cont
#print axioms XuGap.WilsonMoment.point
#print axioms XuGap.WilsonMoment.change
#print axioms XuGap.WilsonMoment.change_twice
#print axioms XuGap.WilsonMoment.decreasing
