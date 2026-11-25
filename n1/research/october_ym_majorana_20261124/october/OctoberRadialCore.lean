-- SPDX-License-Identifier: Apache-2.0
import OctoberMomentumShell

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Stationary MeasureTheory Metric Set
open scoped Topology

/-- Exact integral of the published massive four-dimensional majorant on
    the innermost momentum ball at any positive regulator. -/
theorem radial_core (μ : ℝ) (pos : 0 < μ) :
    (∫ x : Gaia in closedBall 0 μ, ((‖x‖+μ)^4)⁻¹) =
      2*Real.pi^2*(Real.log 2-2/3) := by
  let f (r : ℝ) := ((r+μ)^4)⁻¹
  have polar : (∫ x : Gaia in closedBall 0 μ, f ‖x‖) =
      2*Real.pi^2 * ∫ r in (0:ℝ)..μ, r^3*f r := by
    rw [← integral_indicator measurableSet_closedBall]
    have ind (x : Gaia) : (closedBall (0:Gaia) μ).indicator (fun y => f ‖y‖) x =
        (Iic μ).indicator f ‖x‖ := by
      by_cases h : ‖x‖ ≤ μ <;> simp [Set.indicator,h]
    simp_rw [ind]
    rw [integral_fun_norm_addHaar volume,show Module.finrank ℝ Gaia=4 from finrank_euclideanSpace_fin]
    have vol : volume.real (ball (0:Gaia) 1)=Real.pi^2/2 := by
      rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,solidGaia zero_le_one]
      ring
    have power : (fun y : ℝ => y^(4-1) • ((Iic μ).indicator f y)) =
        (Iic μ).indicator (fun y => y^3*f y) := by
      funext y
      by_cases h : y ≤ μ <;> simp [Set.indicator,h]
    rw [power,setIntegral_indicator measurableSet_Iic,vol,intervalIntegral.integral_of_le pos.le]
    simp only [Set.Ioi_inter_Iic]
    simp
    ring
  let primitive (x : ℝ) := Real.log (x+μ) + 3*μ/(x+μ) -
    (3*μ^2)/(2*(x+μ)^2) + μ^3/(3*(x+μ)^3)
  have derivative (x : ℝ) (hx : x ∈ uIcc 0 μ) :
      HasDerivAt primitive (x^3*f x) x := by
    rw [uIcc_of_le pos.le] at hx
    have hn : 0 < x+μ := add_pos_of_nonneg_of_pos hx.1 pos
    have arg := (hasDerivAt_id x).add_const μ
    have first := (arg.log hn.ne').add ((hasDerivAt_const x (3*μ)).div arg hn.ne')
    have second := first.sub ((hasDerivAt_const x (3*μ^2)).div
      ((arg.pow 2).const_mul 2) (show 2*(x+μ)^2 ≠ 0 by positivity))
    have third := second.add ((hasDerivAt_const x (μ^3)).div
      ((arg.pow 3).const_mul 3) (show 3*(x+μ)^3 ≠ 0 by positivity))
    apply third.congr_deriv
    dsimp [f]
    field_simp [hn.ne']
    ring
  have continuous : ContinuousOn (fun x : ℝ => x^3*f x) (uIcc 0 μ) := by
    rw [uIcc_of_le pos.le]
    apply continuousOn_id.pow 3 |>.mul
    apply ContinuousOn.inv₀ ((continuous_id.add continuous_const).pow 4).continuousOn
    intro x hx
    exact pow_ne_zero 4 (add_pos_of_nonneg_of_pos hx.1 pos).ne'
  have value := intervalIntegral.integral_eq_sub_of_hasDerivAt derivative continuous.intervalIntegrable
  change (∫ x : Gaia in closedBall 0 μ, f ‖x‖) = _
  rw [polar,value]
  simp only [primitive,zero_add,← two_mul,Real.log_mul (by norm_num : (2:ℝ)≠0) pos.ne']
  field_simp
  ring

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.radial_core
