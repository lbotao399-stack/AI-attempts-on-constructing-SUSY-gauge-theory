import ChargeLimit.FSCover

/-! Rounding in period units and the exact physical scale of the curvature correction. -/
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

def snap (N : ℕ+) (x : Space) := (N.val:ℝ)⁻¹ • center ((N.val:ℝ) • x)

def hard (i j : Fin 4) (x : Space) := correction i j (2*Real.pi*‖x‖) x

def shift (i j : Fin 4) (N : ℕ+) (x : Space) := correction i j (mesh N * ‖x‖) x

lemma snap_tends (x : Space) : Tendsto (fun N : ℕ+ => snap N x) atTop (𝓝 x) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    real_top.inv_tendsto_atTop
  refine Eventually.of_forall fun N => ?_
  have hn := period_pos N
  have he : snap N x - x =
      (N.val:ℝ)⁻¹ • (center ((N.val:ℝ) • x) - (N.val:ℝ) • x) := by
    rw [smul_sub,inv_smul_smul₀ hn.ne',snap]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),norm_sub_rev]
  exact mul_le_of_le_one_right (by positivity) (near _)

lemma unit_smul (ht : 0 < t) (x : Space) : unitDir (t • x) = unitDir x := by
  rw [unitDir,unitDir,VectorLoop.dilated_norm ht,smul_smul,mul_inv_rev,
    mul_assoc,inv_mul_cancel₀ ht.ne',mul_one]

lemma hard_scaled (N : ℕ+) (i j : Fin 4) (x : Space) :
    hard i j ((N.val:ℝ)⁻¹ • x) = (N.val:ℝ)^4 * shift i j N x := by
  have hp := inv_pos.mpr (period_pos N)
  rw [hard,correction,shift,correction,unit_smul hp,VectorLoop.dilated_norm hp,
    show 2*Real.pi*((N.val:ℝ)⁻¹*‖x‖) = mesh N * ‖x‖ by rw [mesh,div_eq_mul_inv]; ring,
    mul_inv,inv_inv,mul_pow,mul_assoc]

end ChargeLimit.FiniteScreen
