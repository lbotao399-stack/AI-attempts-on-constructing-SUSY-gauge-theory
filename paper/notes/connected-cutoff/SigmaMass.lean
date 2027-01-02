import MassInsertion
import MarkedPolynomial

/-! # Exact mass generation in the unaveraged chiral variables

Use a determinant-one rescaling of the two fields followed by the
original shear. The computation never inverts the overlap operator.
-/
namespace Paper.Occupied
open Matrix ConnectedCutoff
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem sigma_blocks (C D : Matrix n n ℂ) (z : ℂ) (hz : z ≠ 0) :
    let T := fromBlocks (z⁻¹ • (1 : Matrix n n ℂ)) 0 0 (z • (1 : Matrix n n ℂ))
    Tᵀ * fromBlocks (-(z^2 • C)) C C D * T =
      fromBlocks (-C) C C (z^2 • D) := by
  intro T
  unfold T
  rw [fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply]
  simp only [transpose_smul,transpose_one,transpose_zero,zero_mul,mul_zero,add_zero,zero_add,
    smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_neg,smul_smul,inv_mul_cancel₀ hz,
    mul_inv_cancel₀ hz,one_smul]
  rw [show z⁻¹ * (z⁻¹ * z^2) = 1 by field_simp,one_smul,sq]

private theorem sigma_change (C D : Matrix n n ℂ) {m z : ℂ} (hz : z ≠ 0)
    (hs : z^2 = 1-m) :
    ∃ R : Matrix (n ⊕ n) (n ⊕ n) ℂ, det R = 1 ∧
      Rᵀ * (fromBlocks (-C) C C (C*(D-1)) + (((first (n:=n))ᵀ * (m • C) : Matrix (n ⊕ n) (n) ℂ) * (first (n:=n)))) * R =
      fromBlocks (-C) 0 0 (C*(m • 1 + (1-m) • D)) := by
  let T := fromBlocks (z⁻¹ • (1 : Matrix n n ℂ)) 0 0 (z • (1 : Matrix n n ℂ))
  let S := fromBlocks (1 : Matrix n n ℂ) 1 0 (1 : Matrix n n ℂ)
  have ha : ((first (n:=n))ᵀ * (m • C) : Matrix (n ⊕ n) (n) ℂ) * (first (n:=n)) = fromBlocks (m • C) 0 0 (0 : Matrix n n ℂ) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> simp [first,Matrix.mul_apply,fromCols,Matrix.one_apply]
  have h1 : T.det = 1 := by
    unfold T
    rw [det_fromBlocks_zero₂₁,det_smul,det_smul,det_one,mul_one,mul_one,
      ← mul_pow,inv_mul_cancel₀ hz,one_pow]
  have h2 : S.det = 1 := by unfold S; rw [det_fromBlocks_zero₂₁,det_one,one_mul]
  refine ⟨T*S,by rw [det_mul,h1,h2,one_mul],?_⟩
  have hc : -C + m • C = -(z^2 • C) := by rw [hs]; module
  have ht : Tᵀ * fromBlocks (-(z^2 • C)) C C (C*(D-1)) * T =
      fromBlocks (-C) C C (z^2 • (C*(D-1))) := sigma_blocks _ _ z hz
  rw [ha,fromBlocks_add,hc,add_zero,add_zero,transpose_mul]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc Sᵀ Tᵀ _,Matrix.mul_assoc Sᵀ _ T,ht]
  unfold S
  rw [fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply]
  simp only [transpose_one,transpose_zero,one_mul,mul_one,zero_mul,mul_zero,add_zero,
    zero_add,neg_add_cancel]
  rw [hs,mul_sub,mul_one,mul_add,mul_smul_comm,mul_one,mul_smul_comm]
  congr 1
  module

variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

def sigmaConstant (N : ℕ+) : ℂ :=
  body (partialIntegral (subst first (gaussianOn (-onSpin (N:=N) chargeConj)))) * massIntegral N

theorem sigmaConstant_ne : sigmaConstant N ≠ 0 :=
  mul_ne_zero (gaussian_ne field_unit charge_transpose) mass_ne

theorem sigma_mass (hu : Regular U) (m : ℝ) (hm : m < 1) :
    fiber cut U (gaussianOn ((m:ℂ) • onSpin chargeConj)) =
      sigmaConstant N * Complex.ofReal ((massPoly cut U).eval m) := by
  have hz : (Real.sqrt (1-m) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (sub_pos.mpr hm)).ne'
  have hs : (Real.sqrt (1-m) : ℂ)^2 = 1 - (m:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (sub_nonneg.mpr hm.le)]
    push_cast
    rfl
  obtain ⟨R,hR,he⟩ := sigma_change (onSpin chargeConj) (overlap cut U) hz hs
  have hh := shear_integral he hR 1
  rw [mul_one,map_one,mul_one,partial_first,mul_smul_comm,mul_one,map_smul,smul_eq_mul,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.coe_smul m (1:FieldOp N),Complex.coe_smul (1-m)] at hh
  rw [fiber_apply]
  have ha : subst (first (n:=Component N)) (gaussianOn ((m:ℂ) • onSpin chargeConj)) =
      gaussianOn (((first (n:=Component N))ᵀ * ((m:ℂ) • onSpin chargeConj) : Matrix (Component N ⊕ Component N) (Component N) ℂ) * (first (n:=Component N))) := by
    change subst first (grassExp (form _)) = grassExp (form _)
    rw [exp_subst _ (form_body _)]
    exact congrArg grassExp (subst_form _ _)
  rw [ha,← gaussian_add]
  refine hh.trans ?_
  change _ * berezin (gaussian (onSpin chargeConj * massive cut U m)) = _
  rw [gluino_berezin cut U hu,massPoly_eval,Complex.conj_eq_iff_re.mp (gluino_real cut U hu m),
    sigmaConstant]
  ring

end
end Paper.Occupied
