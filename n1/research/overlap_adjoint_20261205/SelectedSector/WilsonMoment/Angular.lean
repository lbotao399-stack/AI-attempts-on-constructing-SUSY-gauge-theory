import WilsonMoment.Rotation

/-! The two angular derivatives are computed on the full group. They are continuous jointly in the angle and the physical link. -/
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
variable (j : Fin 3) (θ : ℝ)

def velocity (u : SU2) := -Real.sin θ * axis u + Real.cos θ * projection u j

def first (u : SU2) := tilted t j θ u * (t * velocity j θ u)

def second (u : SU2) :=
  first t j θ u * (t * velocity j θ u) + tilted t j θ u * (t * -rotated j θ u)

theorem rotating (u : SU2) : HasDerivAt (fun s => rotated j s u) (velocity j θ u) θ :=
  ((Real.hasDerivAt_cos θ).mul_const _).add ((Real.hasDerivAt_sin θ).mul_const _)

theorem moving (u : SU2) : HasDerivAt (fun s => velocity j s u) (-rotated j θ u) θ := by
  have a := ((Real.hasDerivAt_sin θ).neg.mul_const (axis u)).add
    ((Real.hasDerivAt_cos θ).mul_const (projection u j))
  rw [show -rotated j θ u =
    (-Real.cos θ)*axis u + (-Real.sin θ)*projection u j by unfold rotated; ring]
  exact a

theorem once (u : SU2) : HasDerivAt (fun s => tilted t j s u) (first t j θ u) θ :=
  (((rotating j θ u).sub_const 1).const_mul t).exp

theorem twice (u : SU2) : HasDerivAt (fun s => first t j s u) (second t j θ u) θ :=
  (once t j θ u).mul ((moving j θ u).const_mul t)

theorem rotated_cont : Continuous (Function.uncurry (rotated j)) :=
  ((Real.continuous_cos.comp continuous_fst).mul (cont_axis.comp continuous_snd)).add
    ((Real.continuous_sin.comp continuous_fst).mul ((cont_projection j).comp continuous_snd))

theorem velocity_cont : Continuous (Function.uncurry (velocity j)) :=
  ((Real.continuous_sin.comp continuous_fst).neg.mul (cont_axis.comp continuous_snd)).add
    ((Real.continuous_cos.comp continuous_fst).mul ((cont_projection j).comp continuous_snd))

theorem tilted_cont : Continuous (Function.uncurry (tilted t j)) :=
  (continuous_const.mul ((rotated_cont j).sub continuous_const)).rexp

theorem first_cont : Continuous (Function.uncurry (first t j)) :=
  (tilted_cont t j).mul (continuous_const.mul (velocity_cont j))

theorem second_cont : Continuous (Function.uncurry (second t j)) :=
  ((first_cont t j).mul (continuous_const.mul (velocity_cont j))).add
    ((tilted_cont t j).mul (continuous_const.mul (rotated_cont j).neg))

end
end XuGap.WilsonMoment
#print axioms XuGap.WilsonMoment.velocity
#print axioms XuGap.WilsonMoment.first
#print axioms XuGap.WilsonMoment.second
#print axioms XuGap.WilsonMoment.rotating
#print axioms XuGap.WilsonMoment.moving
#print axioms XuGap.WilsonMoment.once
#print axioms XuGap.WilsonMoment.twice
#print axioms XuGap.WilsonMoment.rotated_cont
#print axioms XuGap.WilsonMoment.velocity_cont
#print axioms XuGap.WilsonMoment.tilted_cont
#print axioms XuGap.WilsonMoment.first_cont
#print axioms XuGap.WilsonMoment.second_cont
