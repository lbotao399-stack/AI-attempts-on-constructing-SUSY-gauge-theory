import ActualPortTargetProperShapeUnitaryEntry432
/-! Exact literal native physical generator action of the proper
spin/site turn or translation on the selected AP cut. The two seam
endpoint factors and original payA are retained inside the same
single global matrix map. No per-label phase or orientation guess. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.Fock YM.Lattice Matrix
open scoped Matrix BigOperators Matrix.Norms.L2Operator Kronecker
noncomputable section
set_option maxHeartbeats 900000
variable {N:Side}

theorem actualPortTargetProperShapeSelectedEntry432(a:Shape)(S:UNI SpinIdx)(d:Site N):
    (actualPortNativeShapeRealCut432 N a S d).val=
      jump (Tofu a N) (fun x=>
        (actualPortSeamSiteSign432 d x*a.payA x*actualPortSeamSiteSign432 d ((Tofu a N) x)) •
          (S.val ⊗ₖ (1:Op (Fin 3)))):=by
  rw [actualPortNativeShapeRealCutSimplify432]
  change jump (Equiv.refl (Site N)) (fun x=>actualPortSeamSiteSign432 d x • (1:Op (SpinIdx×Fin 3)))*
    (actualPortNativeShapeReindex432 N a S).val*
      star (jump (Equiv.refl (Site N)) (fun x=>actualPortSeamSiteSign432 d x • (1:Op (SpinIdx×Fin 3))))=_
  rw [actualPortNativeShapeReindexEntry432,jump_star,jump_mul,jump_mul]
  simp only [Equiv.refl_symm,Equiv.refl_apply,Equiv.refl_trans,Equiv.trans_refl,
    star_smul,star_one,actualPortSeamSignReal432,Matrix.smul_mul,Matrix.mul_smul,
    one_mul,mul_one,smul_smul]
  congr 1
  funext x
  congr 1
  ring

end
end Paper
#print axioms Paper.actualPortTargetProperShapeSelectedEntry432
