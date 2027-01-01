import ChargeLimit.FlatPressure.Limit
import ChargeLimit.MassSpectrum

/-! Use the exact four-cut basis at every period. Each squared singular value is repeated for the twelve spin and color indices. -/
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

def gram (cut : Paper.Lattice N) (m : ℝ) :=
  MassBound.gram m (Contact.C N * flat cut)

def samples (N : ℕ+) (m : ℝ) :=
  Matrix.diagonal fun p : Component N => (MassBound.factor m (eigen p.1) : ℂ)

lemma basis (cut : Paper.Lattice N) :
    star (flat cut) * flat cut * fourier cut =
      fourier cut * Matrix.diagonal (fun p : Component N => (eigen p.1:ℂ)) := by
  ext p q : 1
  rw [Propagator.times_column,Propagator.gram_action (Propagator.column cut q),
    Matrix.mul_diagonal,Pi.smul_apply,Complex.real_smul,mul_comm]
  rfl

theorem diagonalize (cut : Paper.Lattice N) (m : ℝ) :
    gram cut m * fourier cut = fourier cut * samples N m := by
  rw [gram,MassBound.gram,star_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (star (Contact.C N)),Minor.charge_unit,Matrix.one_mul,
    samples,MassBound.diag_shift,Matrix.add_mul,Matrix.mul_add,smul_mul_assoc,
    smul_mul_assoc,mul_smul_comm,mul_smul_comm,Matrix.one_mul,Matrix.mul_one,basis]

lemma basis_unit (cut : Paper.Lattice N) : (fourier cut).det ≠ 0 := by
  have he := congrArg Matrix.det (Propagator.complete cut)
  rw [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,mul_one] at he
  exact left_ne_zero_of_mul ((he.trans_ne (pow_ne_zero _
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr N.pos.ne')))))

theorem determinant (cut : Paper.Lattice N) (m : ℝ) :
    (gram cut m).det = ∏ p : Component N, (MassBound.factor m (eigen p.1):ℂ) := by
  have ht := congrArg Matrix.det (diagonalize cut m)
  rw [Matrix.det_mul,Matrix.det_mul,mul_comm (fourier cut).det,samples,Matrix.det_diagonal] at ht
  exact mul_right_cancel₀ (basis_unit cut) ht

end ChargeLimit.Brillouin
