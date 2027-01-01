import ChargeLimit.FermiDiagonal

/-! Exact per-row and per-column estimates at zero mass. No exceptional seam or size. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Propagator

open Matrix
open Dispersion (Phase Momentum Unitary Anti wave angle phase scalar symbol Joint)
variable {N : ℕ+} {cut : Lattice N} {k l : Lattice N} {z : Phase} {i : Fin 4}

open Dispersion (plane)
variable {u : Component N → ℂ} {A : FieldOp N} {p q : Component N}

lemma diag_sq (A : FieldOp N) (p : Component N) :
    (A * star A) p p = ((∑ q, ‖A p q‖^2 : ℝ) : ℂ) := by
  rw [Matrix.mul_apply,Complex.ofReal_sum,Matrix.star_eq_conjTranspose]
  exact Finset.sum_congr rfl fun q _ => by
    rw [Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem row (cut : Lattice N) (p : Component N) :
    ∑ q, ‖green cut p q‖^2 = moment N :=
  Complex.ofReal_injective ((diag_sq _ _).symm.trans (diagonal cut p))

theorem col (cut : Lattice N) (p : Component N) :
    ∑ q, ‖green cut q p‖^2 = moment N := by
  have h := diag_sq (star (green cut)) p
  rw [star_star,green_normal,diagonal] at h
  apply Complex.ofReal_injective
  simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,norm_star] using h.symm

theorem uniform (cut : Lattice N) (p : Component N) :
    (∑ q, ‖green cut p q‖^2) ≤ 24^2 ∧ (∑ q, ‖green cut q p‖^2) ≤ 24^2 := by
  rw [row,col,show (24:ℝ)^2 = 576 by norm_num]
  exact ⟨(moment_bound N).2,(moment_bound N).2⟩

end ChargeLimit.Propagator
