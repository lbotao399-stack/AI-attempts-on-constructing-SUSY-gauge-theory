import ChargeLimit.FSGrid

/-! The exact Wilson cost changes the logarithmic subtraction by a vanishing quantity, uniformly for arbitrary diverging periods. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FiniteScreen

open Annulus (axis index cell boxes lead)
open Screening (mesh mesh_pos)
open Propagator (label momentum)
open VectorLoop (unitDir)
open Infrared (curve rad ratio omega)
variable {i j : Fin 4} {r s t h C D : ℝ} {x y u v : Space}
variable {N : ℕ+} {k : Lattice N}
open Infrared (fractionOf fraction_bounds scale beta)

theorem cost_limit : Tendsto fractionOf atTop (𝓝 1) := by
  have hπ := (tendsto_const_nhds (x:=Real.pi)).div_atTop real_top
  have ht := ((Real.continuous_sinc.tendsto _).comp hπ).pow 2
  rw [Real.sinc_zero,one_pow] at ht
  exact ht

theorem log_vanish :
    Tendsto (fun N : ℕ+ => (1 - fractionOf N) * Real.log N.val) atTop (𝓝 0) := by
  have hv : Tendsto (fun N : ℕ+ => Real.log N.val / N.val) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp real_top
  have ht := hv.const_mul Real.pi
  rw [mul_zero] at ht
  apply squeeze_zero' _ _ ht
  · filter_upwards [eventually_four] with N n using (Infrared.log_error n).1
  filter_upwards [eventually_four] with N n
  rw [← mul_div_assoc, mul_comm Real.pi, mul_div_assoc]
  have hn : (1:ℝ) ≤ N.val := by exact_mod_cast N.pos
  rw [mul_comm (Real.log _)]
  exact mul_le_mul_of_nonneg_right (fraction_bounds n).2.2 (Real.log_nonneg hn)

end ChargeLimit.FiniteScreen
