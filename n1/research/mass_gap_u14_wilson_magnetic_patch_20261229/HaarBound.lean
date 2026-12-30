import WilsonPatch.HaarFlow

/-!
# Three inverse square roots per integrated plaquette
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open scoped Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 Mat2 fundamental traceReal
  cutoffBump collar gaugeHaar linkMeasure plaquetteWeight)
open XuGap.ActualU1GaugeAdmissionU01 (fund_norm_one fundamental_chord_sq fund_inv fund_mul)
open XuGap.ActualU1GaugeContinuityU01 (fundamental_continuous cutoffBump_continuous)
open XuGap.ActualU2GaugeMass (collar_identity_positive)


def radial (β : ℝ) (i : Fin 3) (u : SU2) :=
  heat β u * (scalar u - β*vector i u^2)

theorem radial_integrable (β : ℝ) (i : Fin 3) : Integrable (radial β i) gaugeHaar :=
  on_group ((heat_cont β).mul (continuous_scalar.sub
    (continuous_const.mul ((continuous_vector i).pow 2))))

theorem radial_sum (β : ℝ) :
    (∫ u, radial β 0 u + radial β 1 u + radial β 2 u ∂gaugeHaar) = 0 := by
  have a : Integrable (fun u => radial β 0 u + radial β 1 u) gaugeHaar :=
    (radial_integrable β 0).add (radial_integrable β 1)
  rw [integral_add a (radial_integrable β 2),
    integral_add (radial_integrable β 0) (radial_integrable β 1)]
  simp only [radial,drift_average,zero_add]

theorem radial_ineq {β : ℝ} (h : 0 ≤ β) (u : SU2) :
    3 * heat β u + (2*β + 3) * (heat β u * (scalar u - 1)) ≤
      radial β 0 u + radial β 1 u + radial β 2 u := by
  have p : 0 ≤ heat β u := (Real.exp_pos _).le
  unfold radial
  have e := scalar_unit u
  have s := mul_nonneg (mul_nonneg p h) (sq_nonneg (1 - scalar u))
  linear_combination s + heat β u * β * e

theorem slope_ineq {β : ℝ} (h : 0 ≤ β) :
    3*meanHeat β + (2*β+3)*meanSlope β ≤ 0 := by
  have a := (on_group (heat_cont β)).const_mul (3:ℝ)
  have b := (on_group ((heat_cont β).mul (continuous_scalar.sub continuous_const :
    Continuous (fun u => scalar u - 1)))).const_mul (2*β+3)
  have c := ((radial_integrable β 0).add (radial_integrable β 1)).add (radial_integrable β 2)
  have t := integral_mono (a.add b) c (radial_ineq h)
  simp only [Pi.add_apply] at t
  rw [integral_add a b,integral_const_mul,integral_const_mul,radial_sum] at t
  exact t

def penalty (β : ℝ) := meanHeat β ^ 2 * (2*β+3)^3

theorem penalty_deriv (β : ℝ) :
    HasDerivAt penalty
      (2*meanHeat β*(2*β+3)^2*(3*meanHeat β+(2*β+3)*meanSlope β)) β := by
  convert ((mean_deriv β).pow 2).mul ((((hasDerivAt_id' β).const_mul 2).add_const 3).pow 3)
    using 1
  ring

theorem penalty_decreasing : AntitoneOn penalty (Set.Ici (0:ℝ)) := by
  have h (x) : DifferentiableAt ℝ penalty x := (penalty_deriv x).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun x _ => (h x).continuousAt.continuousWithinAt)
    (fun x _ => (h x).differentiableWithinAt) ?_
  intro x hx
  have p : 0 ≤ x := interior_subset hx
  rw [(penalty_deriv x).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg zero_le_two (mean_nonneg _)) (sq_nonneg _)) (slope_ineq p)

theorem haar_upper {β : ℝ} (h : 0 ≤ β) :
    meanHeat β ^ 2 * (2*β+3)^3 ≤ 27 := by
  have t := penalty_decreasing (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr h) h
  norm_num [penalty,mean_zero] at t
  exact t

#print axioms XuGap.MagneticGrid.WilsonPatch.radial
#print axioms XuGap.MagneticGrid.WilsonPatch.radial_integrable
#print axioms XuGap.MagneticGrid.WilsonPatch.radial_sum
#print axioms XuGap.MagneticGrid.WilsonPatch.radial_ineq
#print axioms XuGap.MagneticGrid.WilsonPatch.slope_ineq
#print axioms XuGap.MagneticGrid.WilsonPatch.penalty
#print axioms XuGap.MagneticGrid.WilsonPatch.penalty_deriv
#print axioms XuGap.MagneticGrid.WilsonPatch.penalty_decreasing
#print axioms XuGap.MagneticGrid.WilsonPatch.haar_upper

end XuGap.MagneticGrid.WilsonPatch
