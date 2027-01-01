import ChargeLimit.Periodic.Sandwich

/-! Uniform bounds on the normalized diagonal scale at masses proportional to the momentum spacing. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open FiniteDet (momentum slot)
open Screening (mesh mesh_pos)
open Infrared (z)
variable {N : ℕ+} {h m n K L : ℝ} {u v w : Space} {x y : Lattice N}
  {i j a b : Fin 4} {c : Root} {s : Bool} {t : ℂ}

def scalePrice (m : ℝ) := (2 * Real.pi * m)⁻¹

lemma scale_pos (hm : 0 < m) : 0 < scalePrice m := by unfold scalePrice; positivity

lemma period_ge (N : ℕ+) : 1 ≤ (N.val:ℝ) := by exact_mod_cast N.pos

lemma physical_pos (N : ℕ+) (hm : 0 < m) : 0 < mesh N * m := mul_pos (mesh_pos N) hm

lemma scale_eq (N : ℕ+) (m : ℝ) : (mesh N * m)⁻¹ = scalePrice m * N.val := by
  rw [scalePrice,mesh]
  simp [div_eq_mul_inv,mul_comm,mul_assoc]

lemma norm_weight (hh : 0 < h) (u : Space) :
    ‖(weight h u:ℂ)⁻¹‖ = (weight h u)⁻¹ := by
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos hh u)]

lemma diagonal_norm (N : ℕ+) (I : Type) [Fintype I] [DecidableEq I] (hh : 0 < h) :
    ‖A N I h‖ ≤ h⁻¹ := by
  rw [A,l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hh.le)).mpr fun p => ?_
  rw [norm_weight hh]
  exact (inv_le_inv₀ (weight_pos hh _) hh).mpr (mass_le _ _)

lemma scaled (N : ℕ+) (I : Type) [Fintype I] [DecidableEq I] (hh : 0 < h) :
    ‖(h:ℂ) • A N I h‖ ≤ 1 := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_left (diagonal_norm N I hh) hh.le).trans_eq (mul_inv_cancel₀ hh.ne')

lemma bound_A (N : ℕ+) (I : Type) [Fintype I] [DecidableEq I] (hm : 0 < m) :
    ‖A N I (mesh N * m)‖ ≤ scalePrice m * N.val :=
  (diagonal_norm N I (physical_pos N hm)).trans_eq (scale_eq _ _)

end ChargeLimit.VectorLoop.WindowBound
