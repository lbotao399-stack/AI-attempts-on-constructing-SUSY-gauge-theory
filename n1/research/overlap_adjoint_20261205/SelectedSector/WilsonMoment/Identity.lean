import WilsonMoment.Angular

/-! Differentiate Haar invariance twice at the identity, once in each physical transverse direction. Keep the factor of t until positivity is available. -/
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

theorem section_cont {f : ℝ → SU2 → ℝ} (h : Continuous (Function.uncurry f)) (s : ℝ) :
    Continuous (f s) := h.comp (continuous_const (y:=s) |>.prodMk (continuous_id (X:=SU2)))

theorem first_zero : (∫ u, first t j θ u ∂gaugeHaar) = 0 := by
  have h := exchange θ (f:=tilted t j)
    (section_cont (tilted_cont t j))
    (first_cont t j) (fun u s => once t j s u)
  simp_rw [invariant] at h
  exact h.unique (hasDerivAt_const _ _)

theorem second_zero : (∫ u, second t j 0 u ∂gaugeHaar) = 0 := by
  have h := exchange 0 (f:=first t j)
    (section_cont (first_cont t j))
    (second_cont t j) (fun u s => twice t j s u)
  simp_rw [first_zero] at h
  exact h.unique (hasDerivAt_const _ _)

theorem value (u : SU2) :
    second t j 0 u = t * weight t 1 u * (t * (projection u j)^2 - axis u) := by
  simp [second,first,tilted,rotated,velocity,density]
  ring

end
end XuGap.WilsonMoment
#print axioms XuGap.WilsonMoment.section_cont
#print axioms XuGap.WilsonMoment.first_zero
#print axioms XuGap.WilsonMoment.second_zero
#print axioms XuGap.WilsonMoment.value
