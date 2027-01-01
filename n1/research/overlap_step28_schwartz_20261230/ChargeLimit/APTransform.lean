import ChargeLimit.APSite
import ChargeLimit.FermiFourier

/-! Fourier conjugation including the seam, all Dirac indices and the exact site volume. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
open Propagator (fourier)
variable {N : ℕ+} (cut : Lattice N) (A B : FieldOp N)

def back (cut : Lattice N) := ((N.val:ℂ)^4)⁻¹ • star (fourier cut)

lemma left : back cut * fourier cut = 1 := by
  rw [back,smul_mul_assoc,Propagator.columns,inv_smul_smul₀]
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr N.pos.ne')

lemma right : fourier cut * back cut = 1 := mul_eq_one_comm.mp (left cut)

def hat (cut : Lattice N) (A : FieldOp N) := back cut * (A * fourier cut)

lemma hat_mul : hat cut (A * B) = hat cut A * hat cut B := by
  simp only [hat,mul_assoc,← mul_assoc (fourier cut) (back cut),right,Matrix.one_mul]

lemma hat_one : hat cut 1 = 1 := by
  rw [hat,Matrix.one_mul,left]

lemma hat_star : hat cut (star A) = star (hat cut A) := by
  simp only [hat,back,star_mul,star_star,star_smul,star_inv₀,star_pow,star_natCast,
    smul_mul_assoc,mul_assoc]

lemma hat_trace : (hat cut A).trace = A.trace := by
  rw [hat,trace_mul_comm,mul_assoc,right,Matrix.mul_one]

lemma hat_iff : hat cut A = B ↔ A * fourier cut = fourier cut * B := by
  constructor
  · rintro rfl
    rw [hat,← mul_assoc,right,Matrix.one_mul]
  intro h
  rw [hat,h,← mul_assoc,left,Matrix.one_mul]

end ChargeLimit.Screening
