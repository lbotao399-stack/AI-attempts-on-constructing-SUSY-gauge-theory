import ExactContacts.ChordColour

/-!
# Recover the actual adjoint colour at every real radial parameter
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
variable {u v : SU2} {t : ℝ}

theorem colour_factor (a : 0 < scale u t) :
    numerator u t = (scale u t : ℂ) • adMatrix (move u t) := by
  have e (M : Mat2) : chord u t * M * star (chord u t) =
      (scale u t : ℂ) • (fundamental (move u t) * M * star (fundamental (move u t))) := by
    rw [←reconstruct a,star_smul,Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,
      smul_mul_assoc,mul_smul_comm,smul_smul,←pow_two,←Complex.ofReal_pow,
      show rootScale u t ^ 2 = scale u t from Real.sq_sqrt a.le]
  ext i j
  have h := congrArg (fun M => colorCoeff M i) ((matrix_expand u t (colorBasis j)).symm.trans (e _))
  simp only [colorCoeff_add,colorCoeff_smul,colorCoeff_basis,←adjColor_eq_colorCoeff] at h
  simp only [numerator,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,adMatrix,cross,Matrix.one_apply]
  have w := congrArg Complex.ofReal h
  push_cast at w
  simpa only [apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,colorCoeff_add,Complex.ofReal_add] using w

theorem colour_real (a : 0 < scale u t) : colour u t = adMatrix (move u t) := by
  rw [colour,denom_real,colour_factor a,smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast a.ne'),one_smul]

theorem colour_transpose (a : 0 < scale u t) :
    (colour u t)ᵀ = star (adMatrix (move u t)) := by
  rw [colour_real a]
  ext i j
  simp [Matrix.star_eq_conjTranspose,adMatrix]

end ExactContacts.Radial
