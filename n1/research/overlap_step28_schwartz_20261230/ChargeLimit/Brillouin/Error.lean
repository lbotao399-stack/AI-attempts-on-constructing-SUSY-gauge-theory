import ChargeLimit.Brillouin.Round
import ChargeLimit.Brillouin.Log

/-! The inverse gap of a moving sample is dominated by a fixed integrable cubic singularity, uniformly down to zero mass. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brillouin

open Matrix
open Propagator (flat fourier eigen momentum)
open FlatDet (reference)
open Bulk (count)
variable {N : ℕ+} {cut : Paper.Lattice N} {k : Paper.Lattice N} {m r t x y : ℝ}
open Annulus (index cell boxes)
open FiniteScreen (closedCube center period_pos)
open Dispersion (phase scalar)
variable {p q : Space}
open Propagator (label)
open FiniteScreen (near center_eq centers_int centers_sum)
variable {i : Fin 4} {z : ℤ}

lemma error (N : ℕ+) (p : Space) : ‖pick N p - p‖ ≤ 2 * (N.val:ℝ)⁻¹ := by
  have hn := period_pos N
  have hd : pick N p - p = (N.val:ℝ)⁻¹ •
      (center (place N p) - place N p + offset N) := by
    rw [place,sub_add_eq_sub_sub,sub_add_cancel,smul_sub,inv_smul_smul₀ hn.ne']
    rfl
  rw [hd,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),mul_comm]
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (inv_pos.mpr hn).le
  rw [norm_sub_rev]
  linarith only [near (place N p),offset_norm N]

lemma ratio (N : ℕ+) (hp : p ∈ tile) : ‖p‖ ≤ 3 * ‖pick N p‖ := by
  obtain ⟨k,hk⟩ := choice N hp
  have hh := norm_le_norm_sub_add p (pick N p)
  rw [norm_sub_rev] at hh
  have hu := node_large k
  rw [← hk] at hu
  linarith only [hu,hh,error N p]

lemma floor (hm : m ∈ Icc (0:ℝ) 1) (hp : p ∈ tile) (hq : q ∈ closedCube)
    (hr : ‖p‖ ≤ 3 * ‖q‖) : ‖p‖^3/27 ≤ value m q := by
  have hs := pow_le_pow_of_le_one (norm_nonneg p) (radius (subset hp)) (by decide : 2 ≤ 3)
  have hu := pow_le_pow_left₀ (norm_nonneg p) hr 2
  exact le_trans (by linarith only [hs,hu]) (lower hm hq)

lemma floor_at (hm : m ∈ Icc (0:ℝ) 1) (hp : p ∈ tile) :
    ‖p‖^3/27 ≤ value m p :=
  floor hm hp (subset hp) (by linarith only [norm_nonneg p])

end ChargeLimit.Brillouin
