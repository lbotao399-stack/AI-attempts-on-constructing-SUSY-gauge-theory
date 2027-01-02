import WilsonMoment.Equation

/-! A one-sided monotonicity argument at the regular endpoint t = 0. Only the open positive ray is used for the differential inequality. -/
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

theorem increase {f : ℝ → ℝ} (hc : Continuous f)
    (hd : ∀ x : ℝ, 0 < x → ∃ y : ℝ, 0 ≤ y ∧ HasDerivAt f y x) :
    MonotoneOn f (Set.Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _) hc.continuousOn
  · rw [interior_Ici]
    intro x hx
    obtain ⟨y,_,hy⟩ := hd x hx
    exact hy.differentiableAt.differentiableWithinAt
  rw [interior_Ici]
  intro x hx
  obtain ⟨y,h,hy⟩ := hd x hx
  exact hy.deriv.symm ▸ h

def remainder := 3 * normalizer t 1 + 2*t * slope t

def corrected := Real.exp (2*t) * remainder t

theorem dr : HasDerivAt remainder (3*slope t + (2*slope t + 2*t*bend t)) t := by
  have a : HasDerivAt (fun s : ℝ => 2*s) 2 t := by
    simpa using (hasDerivAt_id' t).const_mul 2
  exact ((change t).const_mul 3).add (a.mul (change_twice t))

theorem dc : HasDerivAt corrected (Real.exp (2*t) * 2 * remainder t +
    Real.exp (2*t) * (3*slope t + (2*slope t + 2*t*bend t))) t := by
  have a : HasDerivAt (fun s : ℝ => 2*s) 2 t := by
    simpa using (hasDerivAt_id' t).const_mul 2
  exact a.exp.mul (dr t)

theorem increasing : MonotoneOn corrected (Set.Ici 0) := by
  apply increase (continuous_iff_continuousAt.mpr (fun x => (dc x).continuousAt))
  intro x hx
  refine ⟨-Real.exp (2*x)*slope x, mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.mpr (Real.exp_pos _).le) (decreasing x),?_⟩
  convert dc x using 1
  unfold remainder
  linear_combination -2 * Real.exp (2*x) * ode x hx

theorem strict (ht : 0 ≤ t) : 0 < remainder t := by
  have h : 0 < corrected 0 := by
    have a := BlockNoise.positive 0 1
    simpa [corrected,remainder] using (mul_pos (by norm_num : (0:ℝ) < 3) a)
  exact pos_of_mul_pos_right (h.trans_le (increasing (Set.self_mem_Ici) ht ht))
    (Real.exp_pos _).le

end
end XuGap.WilsonMoment
#print axioms XuGap.WilsonMoment.increase
#print axioms XuGap.WilsonMoment.remainder
#print axioms XuGap.WilsonMoment.corrected
#print axioms XuGap.WilsonMoment.dr
#print axioms XuGap.WilsonMoment.dc
#print axioms XuGap.WilsonMoment.increasing
#print axioms XuGap.WilsonMoment.strict
