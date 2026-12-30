import OriginalActualNativeNonabelianPathStokes948
import XuGap.ActualU1AdjointAlgebraU01

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
open scoped Matrix BigOperators
namespace XuGap.ActualNativeAdjointChord948
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01
open ActualNativeNonabelianPathStokes948
noncomputable section
local instance : NormedAddCommGroup Mat2 := Matrix.frobeniusNormedAddCommGroup
local instance : NormedAddCommGroup Mat3 := Matrix.frobeniusNormedAddCommGroup

theorem frob3_trace (A : Mat3) :
    ‖A‖ = Real.sqrt ((Matrix.trace (Aᴴ*A)).re) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_three, Complex.add_re, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  simp only [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Exact primary adjoint transport chord. -/
def adChord (u v : SU2) : ℝ := ‖adMatrix u-adMatrix v‖

theorem adFrob_right (u : SU2) (A : Mat3) : ‖A*adMatrix u‖ = ‖A‖ := by
  rw [frob3_trace, frob3_trace, Matrix.conjTranspose_mul,
    Matrix.mul_assoc (adMatrix u)ᴴ Aᴴ (A*adMatrix u),
    ← Matrix.mul_assoc Aᴴ A (adMatrix u),
    Matrix.trace_mul_comm (adMatrix u)ᴴ ((Aᴴ*A)*adMatrix u),
    Matrix.mul_assoc]
  rw [show adMatrix u*(adMatrix u)ᴴ=1 from adjoint_unitaryR u, Matrix.mul_one]

theorem adChord_right (u v w : SU2) : adChord (u*w) (v*w)=adChord u v := by
  unfold adChord
  rw [adjoint_mul, adjoint_mul, ← Matrix.sub_mul, adFrob_right]

theorem fundChord_one (u : SU2) :
    chord u 1 = Real.sqrt (4*(1-(fundamental u 0 0).re)) := by
  unfold chord
  rw [show fundamental (1:SU2)=1 from rfl, frob_trace]
  congr 1
  have h : (fundamental u-1)ᴴ * (fundamental u-1) =
      1+1-(fundamental u)ᴴ-fundamental u := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.sub_mul, fundamental_star_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]
    abel
  rw [h, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_conjTranspose]
  have hs : (Matrix.trace (fundamental u)).re = 2*(fundamental u 0 0).re := by
    nth_rw 1 [ActualU1GaugeAdmissionU01.fundamental_form u]
    simp [Matrix.trace, Fin.sum_univ_two, Complex.star_def, Complex.add_re]
    ring
  simp only [Matrix.trace_one, Fintype.card_fin, Complex.sub_re, Complex.add_re,
    Complex.star_def, Complex.conj_re, Complex.natCast_re, hs]
  ring

theorem adChord_one (u : SU2) :
    adChord u 1 = Real.sqrt (8*(1-(fundamental u 0 0).re^2)) := by
  unfold adChord
  rw [adjoint_one, frob3_trace]
  congr 1
  have h : (adMatrix u-1)ᴴ * (adMatrix u-1) =
      1+1-(adMatrix u)ᴴ-adMatrix u := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.sub_mul,
      show (adMatrix u)ᴴ*adMatrix u=1 from adjoint_unitaryL u,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  rw [h, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_conjTranspose]
  simp only [Matrix.trace_one, Fintype.card_fin, Complex.sub_re, Complex.add_re,
    Complex.star_def, Complex.conj_re, Complex.natCast_re, adjoint_trace_real]
  ring

theorem adChord_le (u v : SU2) : adChord u v ≤ 2*chord u v := by
  have h1 := adChord_right u v v⁻¹
  have h2 := chord_right u v v⁻¹
  rw [mul_inv_cancel] at h1 h2
  rw [← h1, ← h2, adChord_one, fundChord_one]
  let s := (fundamental (u*v⁻¹) 0 0).re
  have hn := XuGap.ActualSU2HaarU01.unitary_entry_norm (u*v⁻¹).val 0 0
  change ‖fundamental (u*v⁻¹) 0 0‖ ≤ 1 at hn
  have hs : |s| ≤ 1 := le_trans (Complex.abs_re_le_norm _) hn
  have hsl : -1 ≤ s := (abs_le.mp hs).1
  have hsu : s ≤ 1 := (abs_le.mp hs).2
  change Real.sqrt (8*(1-s^2)) ≤ 2*Real.sqrt (4*(1-s))
  have hpos : 0 ≤ 4*(1-s) := by linarith
  have hpos' : 0 ≤ 8*(1-s^2) := by nlinarith [mul_nonneg (sub_nonneg.mpr hsu) (by linarith : 0 ≤ 1+s)]
  have hsq1 := Real.sq_sqrt hpos
  have hsq2 := Real.sq_sqrt hpos'
  nlinarith [sq_nonneg (1-s), Real.sqrt_nonneg (4*(1-s)),
    Real.sqrt_nonneg (8*(1-s^2))]

end
end XuGap.ActualNativeAdjointChord948
#print axioms XuGap.ActualNativeAdjointChord948.frob3_trace
#print axioms XuGap.ActualNativeAdjointChord948.fundChord_one
#print axioms XuGap.ActualNativeAdjointChord948.adChord_one
#print axioms XuGap.ActualNativeAdjointChord948.adChord_le
