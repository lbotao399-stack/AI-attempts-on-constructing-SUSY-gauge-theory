import YM.CF.Fock.Salary
import YM.CF.Phase.Global
/-! Exact determinant-line norm when the constant native quaternionic
pairing is invariant under the actual occupied projection. -/
namespace Paper
open YM YM.CF YM.CF.Fock YM.CF.Phase Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n]
set_option maxHeartbeats 500000

theorem actualPortFilledConstantUnit432(P C:Op n)(hP:IsStarProjection P)
    (hC:Cᵀ= -C)(hu:C*star C=1)(hPC:P*C=C*cc P):
    ‖filled P C‖=1:=by
  have hb:body P C=P*C:=by
    unfold body
    rw [mul_assoc,←hPC,←mul_assoc,hP.isIdempotentElem.eq]
  have hh:shrinkV P C=1:=by
    unfold shrinkV
    rw [hb,star_mul,hP.isSelfAdjoint.star_eq]
    calc
      _=P*(C*star C)*P+(1-P):=by noncomm_ring
      _=1:=by rw [hu,mul_one,hP.isIdempotentElem.eq];noncomm_ring
  have h:=determinant_filled hP hC
  rw [hh,Matrix.det_one,norm_one] at h
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (show 4≠0 by decide)).mp (h.symm.trans (by norm_num))

theorem actualPortSizedFilledConstant432(P C:Op n)(hP:IsStarProjection P)
    (hC:Cᵀ= -C)(hu:C*star C=1)(hPC:P*C=C*cc P):
    sized (filled P C)=filled P C:=by
  unfold sized
  rw [actualPortFilledConstantUnit432 P C hP hC hu hPC,Complex.ofReal_one,inv_one,one_smul]
end
end Paper
#print axioms Paper.actualPortFilledConstantUnit432
#print axioms Paper.actualPortSizedFilledConstant432
