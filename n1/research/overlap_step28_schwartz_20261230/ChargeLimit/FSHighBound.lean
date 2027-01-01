import ChargeLimit.FSHighPoint
import ChargeLimit.FSCellIntegral

/-! A fixed integrable majorant for the physical momentum integral, including the moving odd-period boundary. -/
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

lemma domain_sub (hx : (N.val:ℝ) • x ∈ boxes N) : x ∈ VectorLoop.zone := by
  have hn := period_pos N
  have hb := box_size hx
  rw [VectorLoop.dilated_norm hn,mul_comm (2:ℝ),mul_le_mul_iff_right₀ hn] at hb
  intro i
  have hi : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  exact hi.trans (hb.trans (by linarith [Real.pi_gt_three]))

def major (C : ℝ) := VectorLoop.zone.indicator (fun x : Space => C/‖x‖^3)

lemma major_int (hc : 0 ≤ C) : Integrable (major C) :=
  (VectorLoop.third_integrable hc).integrable_indicator VectorLoop.zone_meas

lemma high_bound (i j : Fin 4) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {N : ℕ+}, 4 ≤ N.val → ∀ {x : Space}, 0 < ‖x‖ → ‖high N i j x‖ ≤ major C x := by
  obtain ⟨A,hA,a⟩ := snap_bound i j
  refine ⟨A+192,by positivity,?_⟩
  intro N n x hx
  rw [Real.norm_eq_abs,high,major]
  split
  · rename_i h
    rw [Set.indicator_of_mem (domain_sub h),add_div]
    exact (abs_add_le _ _).trans (add_le_add (a n hx h) (edge_bound i j hx))
  rw [abs_zero]
  exact Set.indicator_nonneg (fun _ _ => by positivity) _

end ChargeLimit.FiniteScreen
