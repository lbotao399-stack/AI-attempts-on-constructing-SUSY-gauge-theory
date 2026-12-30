import Paper.PairSource

/-! # The contact-subtracted propagator off the zero set

At zero modes the exterior coefficients remain defined. The inverse
in this file is used only when the massless determinant is nonzero. -/

namespace Paper.PairFlip
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+}

def propagator (D : FieldOp N) := D⁻¹-1

variable (cut : Lattice N) (V : GaugeField N) (r : Regular V)
    (n : (overlap cut V).det ≠ 0)
include r n

theorem anti :
    let K := propagator (overlap cut V)
    onSpin gammaFive * K + K * onSpin gammaFive = 0 := by
  let D := overlap cut V
  let G := onSpin (N:=N) gammaFive
  have a : D⁻¹*D=1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr n)
  have b : D*D⁻¹=1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr n)
  have h : G*D+D*G=2 • (D*G*D) := (step02 cut V r).2.2.2.1
  have e := congrArg (fun M => D⁻¹*M*D⁻¹) h
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    mul_assoc D⁻¹ (G*D),mul_assoc G,b,mul_one,← mul_assoc D⁻¹ D,a,one_mul,
    ← mul_assoc D⁻¹ _ D,← mul_assoc D⁻¹ D,a,one_mul,mul_assoc G,b,mul_one] at e
  change G*(D⁻¹-1)+(D⁻¹-1)*G=0
  rw [mul_sub,sub_mul,one_mul,mul_one]
  rw [two_smul] at e
  linear_combination (norm:=abel) e

theorem skew :
    star (propagator (overlap cut V)) = -propagator (overlap cut V) := by
  let D := overlap cut V
  have a : D⁻¹*D=1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr n)
  have b : D*D⁻¹=1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr n)
  have j : star D⁻¹ * star D=1 := by rw [← star_mul,b,star_one]
  letI : CStarAlgebra (FieldOp N) := YM.CF.opCStarAlgebra
  have s := YM.CF.Lat.band adjointHom V cut (plaq_regular V r)
  have h := overlap_real (YM.CF.Lat.frame adjointHom V cut) s
  rw [overlap_is cut V r] at h
  change D+star D=2 • (star D*D) at h
  have e := congrArg (fun M => star D⁻¹*M*D⁻¹) h
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,j,one_mul,
    mul_assoc,b,mul_one,← mul_assoc,j,one_mul,b,two_smul] at e
  change star (D⁻¹-1)= -(D⁻¹-1)
  rw [star_sub,star_one]
  linear_combination (norm:=abel) e

theorem reality :
    let K := propagator (overlap cut V)
    onSpin realForm*K.map star=K*onSpin realForm := by
  let D := overlap cut V
  let J := onSpin (N:=N) realForm
  have a : D⁻¹*D=1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr n)
  have b : D*D⁻¹=1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr n)
  let g : FieldOp N →+* FieldOp N := (starRingEnd ℂ).mapMatrix
  have d : J*g D=D*J := overlap_conj cut V r
  have u := congrArg (fun M => D⁻¹*M*g D⁻¹) d
  rw [mul_assoc D⁻¹, mul_assoc J,← map_mul,b,map_one,mul_one,← mul_assoc D⁻¹ D,a,one_mul] at u
  change J*g (D⁻¹-1)=(D⁻¹-1)*J
  rw [map_sub,map_one,mul_sub,sub_mul,one_mul,mul_one,u]

end
end Paper.PairFlip
