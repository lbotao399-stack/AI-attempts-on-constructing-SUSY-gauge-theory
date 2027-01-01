import ChargeLimit.FermiGram
import Paper.ZeroMode

/-! Two-sided free inverse and action of its Gram matrix. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Propagator

open Matrix
open Dispersion (Phase Momentum Unitary Anti wave angle phase scalar symbol Joint)
variable {N : ℕ+} {cut : Lattice N} {k l : Lattice N} {z : Phase} {i : Fin 4}

open Dispersion (plane)
variable {u : Component N → ℂ} {A : FieldOp N} {p q : Component N}

def green (cut : Lattice N) := (flat cut)⁻¹

lemma cancels (cut : Lattice N) : green cut * flat cut = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (free_det cut))

lemma right (cut : Lattice N) : flat cut * green cut = 1 :=
  mul_eq_one_comm.mp (cancels cut)

lemma gram_cancel (cut : Lattice N) :
    green cut * star (green cut) * (star (flat cut) * flat cut) = 1 := by
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (green cut),← star_mul,right,star_one,
    Matrix.mul_one,cancels]

lemma green_normal (cut : Lattice N) :
    star (green cut) * green cut = green cut * star (green cut) := by
  have he : star (green cut) * green cut * (star (flat cut) * flat cut) = 1 := by
    rw [← normal,← Matrix.mul_assoc,Matrix.mul_assoc (star _),cancels,
      Matrix.mul_one,← star_mul,right,star_one]
  rw [← Matrix.mul_one (star _ * green cut),← mul_eq_one_comm.mp (gram_cancel cut),
    ← Matrix.mul_assoc,he,Matrix.one_mul]

theorem green_action (h : Joint cut (frequency k) u) :
    (green cut * star (green cut)) *ᵥ u = (eigen k)⁻¹ • u := by
  rw [eq_inv_smul_iff₀ (eigen_pos k).ne']
  rw [← Matrix.mulVec_smul,← gram_action h,Matrix.mulVec_mulVec,gram_cancel,Matrix.one_mulVec]

end ChargeLimit.Propagator
