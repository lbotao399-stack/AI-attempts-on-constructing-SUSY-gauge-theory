import XuGap.WardImbalanceHolder
import XuGap.WardImbalanceDifference

/-!
# Jensen comparison on the original massive measure
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

variable (hm : 0 < m)
include hm

theorem response_nn (t : ℝ) : 0 ≤ response r m t := by
  rw [response_eq r m hm]
  exact integral_nonneg fun _ => (Real.exp_pos _).le

theorem cubic_response (t : ℝ) :
    response r m t ≤ response r m t ^ 3 * response r m (-2*t) := by
  letI : IsProbabilityMeasure (law r m) := normalized _ _ r.geometry.even hm
  let h := response r m t
  have hb : 0 ≤ h := response_nn r m hm t
  let f (s : ℝ) (U : r.gaugeConfig) := Real.exp (s * (indexValue r U:ℝ)/2)
  have hf (s : ℝ) : Integrable (f s) (law r m) := exp_int r m hm s
  have H : (∫ _U, 3*h ∂law r m) ≤
      ∫ U, h^3 * f (-2*t) U + 2 * f t U ∂law r m :=
    integral_mono (integrable_const _)
      (((hf (-2*t)).const_mul _).add ((hf t).const_mul _))
      (fun U => exp_tangent (indexValue r U) h t hb)
  rw [integral_const,show (law r m).real Set.univ = 1 by simp,one_smul,integral_add ((hf _).const_mul _)
      ((hf _).const_mul _),integral_const_mul,integral_const_mul] at H
  have ha (s : ℝ) : (∫ U, f s U ∂law r m) = response r m s :=
    (response_eq r m hm s).symm
  rw [ha,ha] at H
  unfold h at H
  linarith only [H]

#print axioms XuGap.WardImbalance.response_nn
#print axioms XuGap.WardImbalance.cubic_response

end XuGap.WardImbalance
