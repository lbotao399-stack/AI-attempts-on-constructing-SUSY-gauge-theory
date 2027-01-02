import WilsonMoment.Derivative

/-! Use the original four real quaternion entries of the fundamental representation. The half squared chord equals one minus the real first entry. -/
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

def axis (u : SU2) := (fundamental u 0 0).re

def projection (u : SU2) : Fin 3 → ℝ :=
  ![(fundamental u 0 0).im,(fundamental u 0 1).re,(fundamental u 0 1).im]

theorem unit (u : SU2) :
    axis u ^ 2 + (projection u 0)^2 + (projection u 1)^2 + (projection u 2)^2 = 1 :=
  physicalUnitNorm u

theorem cont_axis : Continuous axis := by
  have h : Continuous fundamental := continuous_subtype_val.comp continuous_subtype_val
  exact Complex.continuous_re.comp (h.matrix_elem 0 0)

theorem cont_projection (j : Fin 3) : Continuous (fun u => projection u j) := by
  have h : Continuous fundamental := continuous_subtype_val.comp continuous_subtype_val
  fin_cases j
  · exact Complex.continuous_im.comp (h.matrix_elem 0 0)
  · exact Complex.continuous_re.comp (h.matrix_elem 0 1)
  · exact Complex.continuous_im.comp (h.matrix_elem 0 1)

theorem action (u : SU2) : chord u^2/2 = 1-axis u := by
  rw [chord_sq,axis]
  ring

theorem density (u : SU2) :
    weight t 1 u = Real.exp (t * (axis u - 1)) := by
  rw [weight,action]
  congr 1
  ring

theorem continuous_density : Continuous (fun z : ℝ × SU2 => weight z.1 1 z.2) := by
  simp_rw [density]
  exact (continuous_fst.mul ((cont_axis.comp continuous_snd).sub continuous_const)).rexp

end
end XuGap.WilsonMoment
#print axioms XuGap.WilsonMoment.axis
#print axioms XuGap.WilsonMoment.projection
#print axioms XuGap.WilsonMoment.unit
#print axioms XuGap.WilsonMoment.cont_axis
#print axioms XuGap.WilsonMoment.cont_projection
#print axioms XuGap.WilsonMoment.action
#print axioms XuGap.WilsonMoment.density
#print axioms XuGap.WilsonMoment.continuous_density
