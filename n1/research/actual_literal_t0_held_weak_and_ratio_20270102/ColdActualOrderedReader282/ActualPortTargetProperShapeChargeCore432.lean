import ActualPortTargetProperShapeUnitaryEntry432
import ActualPortNativeProperShapeChargeSpin432
import ActualPortSeamBerezin432
/-! True AP signed proper shape preserves the actual target
charge form and determinant-one Berezin orientation. One whole
unitary on all Spin×color×site fields; no per-word phase. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.Fock YM.CF.SU YM.Lattice Matrix
open scoped Matrix BigOperators Matrix.Norms.L2Operator Kronecker
noncomputable section
set_option maxHeartbeats 1000000
variable {N:Side}

theorem actualPortJumpTranspose432 {X n:Type*}[Fintype X][DecidableEq X][Fintype n][DecidableEq n]
    (f:Equiv.Perm X)(A:X→Op n):
    (jump f A)ᵀ=jump f.symm (fun x=>(A (f.symm x))ᵀ):=by
  ext ⟨x,i⟩ ⟨y,j⟩
  by_cases h:f y=x
  · rw [Matrix.transpose_apply,jump_apply,if_pos h,jump_apply]
    have hh:f.symm x=y:=(Equiv.symm_apply_eq f).mpr h.symm
    rw [if_pos hh,hh]
    rfl
  · have hh:f.symm x≠y:=by intro h';apply h;exact (Equiv.symm_apply_eq f).mp h' |>.symm
    rw [Matrix.transpose_apply,jump_apply,if_neg h,jump_apply,if_neg hh]

theorem actualPortNativeShapeReindexCharge432(a:Shape)(S:UNI SpinIdx)(h:JetS a.s false false S):
    (actualPortNativeShapeReindex432 N a S).val*spin N (Fin 3) actualPortTargetChargeLight432*
      (actualPortNativeShapeReindex432 N a S).valᵀ=spin N (Fin 3) actualPortTargetChargeLight432:=by
  rw [actualPortNativeShapeReindexEntry432]
  unfold spin
  rw [actualPortJumpTranspose432,jump_mul,jump_mul]
  simp only [Equiv.trans_refl,Equiv.refl_apply,Equiv.self_trans_symm,Equiv.symm_apply_apply]
  congr 1
  funext x
  simp only [Matrix.transpose_smul,←Matrix.kroneckerMap_transpose,Matrix.transpose_one,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,op_kron_mul,one_mul,mul_one,
    actualPortNativeProperSpinCharge432 a.s S h,a.reflex,one_smul]

theorem actualPortNativeSeamCharge432(d:Site N):
    (actualPortSeamUnitary432 N (Fin 3) d).val*spin N (Fin 3) actualPortTargetChargeLight432*
      (actualPortSeamUnitary432 N (Fin 3) d).valᵀ=spin N (Fin 3) actualPortTargetChargeLight432:=by
  rw [actualPortSeamUnitaryTranspose432]
  change jump (Equiv.refl _) (fun x=>actualPortSeamSiteSign432 d x • (1:Op (SpinIdx×Fin 3)))*
    jump (Equiv.refl _) (fun _=>actualPortTargetChargeLight432 ⊗ₖ (1:Op (Fin 3)))*
    jump (Equiv.refl _) (fun x=>actualPortSeamSiteSign432 d x • (1:Op (SpinIdx×Fin 3)))=_
  rw [jump_mul,jump_mul]
  simp only [Equiv.refl_trans,Equiv.refl_apply,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,one_mul,mul_one,actualPortSeamSiteSignSquare432,one_smul]
  rfl

theorem actualPortNativeSeamStar432(d:Site N):
    star (actualPortSeamUnitary432 N (Fin 3) d).val=(actualPortSeamUnitary432 N (Fin 3) d).val:=by
  change star (jump (Equiv.refl (Site N)) (fun x=>actualPortSeamSiteSign432 d x • (1:Op (SpinIdx×Fin 3))))=_
  rw [jump_star]
  simp only [Equiv.refl_symm,Equiv.refl_apply,star_smul,star_one,actualPortSeamSignReal432]
  rfl

theorem actualPortTargetShapeCharge432(a:Shape)(S:UNI SpinIdx)(h:JetS a.s false false S)(d:Site N):
    (actualPortNativeShapeRealCut432 N a S d).val*spin N (Fin 3) actualPortTargetChargeLight432*
      (actualPortNativeShapeRealCut432 N a S d).valᵀ=spin N (Fin 3) actualPortTargetChargeLight432:=by
  rw [actualPortNativeShapeRealCutSimplify432]
  change ((actualPortSeamUnitary432 N (Fin 3) d).val*(actualPortNativeShapeReindex432 N a S).val*
    star (actualPortSeamUnitary432 N (Fin 3) d).val) * _ *
      ((actualPortSeamUnitary432 N (Fin 3) d).val*(actualPortNativeShapeReindex432 N a S).val*
        star (actualPortSeamUnitary432 N (Fin 3) d).val)ᵀ=_
  rw [actualPortNativeSeamStar432,Matrix.transpose_mul,Matrix.transpose_mul]
  let E:=(actualPortSeamUnitary432 N (Fin 3) d).val
  let W:=(actualPortNativeShapeReindex432 N a S).val
  let C:Op (Tx N (Fin 3)):=spin N (Fin 3) actualPortTargetChargeLight432
  have he:E*C*Eᵀ=C:=actualPortNativeSeamCharge432 d
  have hw:W*C*Wᵀ=C:=actualPortNativeShapeReindexCharge432 a S h
  change E*W*E*C*(Eᵀ*(Wᵀ*Eᵀ))=C
  calc
    _=E*(W*(E*C*Eᵀ)*Wᵀ)*Eᵀ:=by noncomm_ring
    _=C:=by rw [he,hw,he]


end
end Paper
#print axioms Paper.actualPortJumpTranspose432
#print axioms Paper.actualPortNativeShapeReindexCharge432
#print axioms Paper.actualPortNativeSeamCharge432
#print axioms Paper.actualPortNativeSeamStar432
#print axioms Paper.actualPortTargetShapeCharge432
