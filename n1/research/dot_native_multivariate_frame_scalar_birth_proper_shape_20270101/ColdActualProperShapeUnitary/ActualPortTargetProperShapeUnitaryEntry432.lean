import ActualPortTargetProperShapeCovariance432
/-! Literal entries of the actual transported native shape unitary:
AP wind times spin on actual site permutation, identity in real
color. Constant Majorana color basis commutes with this unitary,
so no color-dependent artificial site action is introduced. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.Fock YM.CF.SU YM.Lattice Matrix
open scoped Matrix BigOperators Kronecker Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 900000
variable {N:Side}

theorem actualPortNativeShapeReindexEntry432(a:Shape)(S:UNI SpinIdx):
    (actualPortNativeShapeReindex432 N a S).val=
      jump (Tofu a N) (fun x=>a.payA x • (S.val ⊗ₖ (1:Op (Fin 3)))):=by
  ext ⟨x,b,c⟩ ⟨y,d,e⟩
  change (mealU a S inert N).val (x,b,(0,c)) (y,d,(0,e))=_
  simp [mealU,portX,milU,spinQ,inert,jump_apply,Matrix.kronecker_apply,Matrix.one_apply]

theorem actualPortNativeShapeColorCommute432(a:Shape)(S:UNI SpinIdx):
    Commute (actualPortColorChange432 N actualPortColorPauliUnitary432)
      (actualPortNativeShapeReindex432 N a S):=by
  apply Subtype.ext
  change (actualPortColorChange432 N actualPortColorPauliUnitary432).val*
      (actualPortNativeShapeReindex432 N a S).val=
      (actualPortNativeShapeReindex432 N a S).val*
        (actualPortColorChange432 N actualPortColorPauliUnitary432).val
  rw [actualPortNativeShapeReindexEntry432]
  change jump (Equiv.refl (Site N)) (fun _=>(1:Op SpinIdx)⊗ₖ actualPortColorPauliUnitary432.val)*
    jump (Tofu a N) (fun x=>a.payA x • (S.val ⊗ₖ (1:Op (Fin 3))))=
      jump (Tofu a N) (fun x=>a.payA x • (S.val ⊗ₖ (1:Op (Fin 3))))*
        jump (Equiv.refl (Site N)) (fun _=>(1:Op SpinIdx)⊗ₖ actualPortColorPauliUnitary432.val)
  rw [jump_mul,jump_mul]
  simp only [Equiv.refl_trans,Equiv.refl_apply,Equiv.trans_refl]
  congr 1
  funext x
  simp [Matrix.mul_smul,Matrix.smul_mul,op_kron_mul]

theorem actualPortNativeShapeRealCutSimplify432(a:Shape)(S:UNI SpinIdx)(d:Site N):
    actualPortNativeShapeRealCut432 N a S d=
      actualPortSeamUnitary432 N (Fin 3) d*
        actualPortNativeShapeReindex432 N a S*star (actualPortSeamUnitary432 N (Fin 3) d):=by
  let E:=actualPortSeamUnitary432 N (Fin 3) d
  let C:=actualPortColorChange432 N actualPortColorPauliUnitary432
  let W:=actualPortNativeShapeReindex432 N a S
  have h:Commute C W:=actualPortNativeShapeColorCommute432 a S
  change E*(C*(W*(star C*star E)))=E*W*star E
  have hc:C*W*star C=W:=by rw [h.eq,mul_assoc,show C*star C=1 from Unitary.mul_star_self C,mul_one]
  rw [←mul_assoc C W,←mul_assoc (C*W),hc,mul_assoc]
end
end Paper
#print axioms Paper.actualPortNativeShapeReindexEntry432
#print axioms Paper.actualPortNativeShapeColorCommute432
#print axioms Paper.actualPortNativeShapeRealCutSimplify432
