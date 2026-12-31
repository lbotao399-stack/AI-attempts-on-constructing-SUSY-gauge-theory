import ChargeLimit.EuclideanPair
import Mathlib.Topology.Instances.Matrix

/-! The separated charged Wick pair. Work in the old spin frame of
the free reference, so Cₒ = −Paper.chargeConj. All four coordinates
and the chirality blocks refer to the actual article matrices. -/
noncomputable section
open Paper Matrix Complex
open scoped Real
namespace ChargeLimit.Free

abbrev Weyl := Matrix (Fin 2) (Fin 2) ℂ
abbrev Dirac := Matrix (Fin 4) (Fin 4) ℂ

def oldC : Dirac := -Paper.chargeConj

lemma oldC_inverse : oldC⁻¹ = Paper.chargeConj := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oldC,Paper.chargeConj,Matrix.mul_apply,Fin.sum_univ_four]

def gammaLower (μ : Fin 4) : Weyl :=
  (Paper.gamma μ).submatrix (Fin.natAdd 2) (Fin.castAdd 2)

lemma lower (x : X) :
    (∑ μ, (x μ : ℂ) • gammaLower μ) =
      !![(x 3:ℂ)+I*x 2, I*x 0+x 1; I*x 0-x 1,(x 3:ℂ)-I*x 2] := by
  rw [Fin.sum_univ_four]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gammaLower,Paper.gamma,Matrix.submatrix_apply] <;> ring

def oldUpper := (oldC⁻¹).submatrix (Fin.castAdd 2) (Fin.castAdd 2)

lemma oldUpper_det : oldUpper.det = 1 := by
  rw [oldUpper,oldC_inverse,Matrix.det_fin_two]
  change (0:ℂ)*0 - 1*(-1) = 1
  norm_num

def slash (x : X) : Weyl := -(∑ μ, (x μ : ℂ) • gammaLower μ) * oldUpper

theorem slash_det (x : X) : (slash x).det = (‖x‖:ℂ)^2 := by
  rw [slash,Matrix.det_mul,oldUpper_det,mul_one,Matrix.det_neg,lower,Matrix.det_fin_two,
    ← Complex.ofReal_pow,EuclideanSpace.norm_sq_eq,Fin.sum_univ_four]
  simp [Real.norm_eq_abs]
  linear_combination (-(x 0:ℂ)^2 - (x 2:ℂ)^2) * Complex.I_sq

def propagator (x : X) : Weyl := ((π:ℂ)^2 * (‖x‖:ℂ)^4)⁻¹ • slash x

theorem propagator_det (x : X) :
    (propagator x).det = 1 / ((π:ℂ)^4 * (‖x‖:ℂ)^6) := by
  rw [propagator,Matrix.det_smul,Fintype.card_fin,slash_det]
  by_cases hx : x = 0
  · simp [hx]
  have h : (‖x‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

end ChargeLimit.Free
