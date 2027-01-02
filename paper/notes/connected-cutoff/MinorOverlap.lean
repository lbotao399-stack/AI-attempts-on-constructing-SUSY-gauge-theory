import PhysicalKernel

/-! # Gram matrices of the massless and massive overlap operators

The mass deformation shifts the squared singular values by an affine map.
Charge conjugation preserves the Gram matrix. The determinant is evaluated
with the same Pfaffian orientation as the gluino integral.
-/

namespace Paper.Occupied
open Matrix YM.CF
open scoped MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

/-- The overlap and its complement have Gram matrices summing to one. -/
theorem overlap_gram_complement (h : Regular U) :
    1 - star (overlap cut U) * overlap cut U =
      star (1 - overlap cut U) * (1 - overlap cut U) := by
  obtain ⟨V,hV,_,eq⟩ := overlap_form cut U h
  rw [eq]
  simp only [star_sub,star_one,star_smul,star_trivial,star_add,sub_mul,mul_sub,
    smul_mul_assoc,mul_smul_comm,add_mul,mul_add,one_mul,mul_one,hV]
  module

theorem overlap_gram_le (h : Regular U) :
    star (overlap cut U) * overlap cut U ≤ 1 := by
  rw [← sub_nonneg,overlap_gram_complement cut U h]
  exact star_mul_self_nonneg _

theorem massive_gram (h : Regular U) (m : ℝ) :
    star (massive cut U m) * massive cut U m =
      m^2 • (1 : FieldOp N) + (1-m^2) • (star (overlap cut U) * overlap cut U) := by
  obtain ⟨V,hV,_,eq⟩ := overlap_form cut U h
  rw [massive,eq]
  simp only [star_add,star_one,star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,
    add_mul,mul_add,one_mul,mul_one,hV]
  module

theorem charge_gram (D : FieldOp N) :
    star (onSpin chargeConj * D) * (onSpin chargeConj * D) = star D * D := by
  have hc : chargeConjᵀ * chargeConj = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [chargeConj,Matrix.mul_apply,Fin.sum_univ_four]
  have hs : star (onSpin (N:=N) chargeConj) = (onSpin chargeConj)ᵀ := by
    have he := (spin_conj (N:=N) chargeConj).trans (congrArg onSpin charge_conj)
    ext i j
    exact congrFun (congrFun he j) i
  rw [star_mul, mul_assoc, ← mul_assoc (star (onSpin chargeConj)), hs, spin_transpose,
    spin_mul, hc, spin_one, one_mul]

theorem massive_gram_det (h : Regular U) (m : ℝ) :
    ‖det (star (massive cut U m) * massive cut U m)‖ =
      ‖gluinoIntegral cut U m 0‖^4 := by
  rw [det_mul,star_eq_conjTranspose,det_conjTranspose,norm_mul,norm_star,
    ← gluino_sq cut U h m,norm_pow]
  ring

end
end Paper.Occupied
