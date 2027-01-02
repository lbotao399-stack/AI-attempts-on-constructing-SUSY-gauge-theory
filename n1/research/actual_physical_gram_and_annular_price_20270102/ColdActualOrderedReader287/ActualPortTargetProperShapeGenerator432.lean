import ActualPortTargetProperShapeSelectedEntry432
import ActualPortGrassmannCongruence432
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

theorem actualPortTargetProperShapeGen432 [LinearOrder (Tx N (Fin 3))]
    (a:Shape)(S:UNI SpinIdx)(d:Site N)(x:Site N)(i:SpinIdx)(c:Fin 3):
    ExteriorAlgebra.map (actualPortNativeShapeRealCut432 N a S d).valᵀ.toLin'
      (actualPortGrassGen432 (x,i,c))=
      ∑j:Tx N (Fin 3),
        (if (Tofu a N) x=j.1 then
          (actualPortSeamSiteSign432 d x*a.payA x*actualPortSeamSiteSign432 d ((Tofu a N) x)) *
          S.val i j.2.1 * (1:Op (Fin 3)) c j.2.2 else 0) • actualPortGrassGen432 j:=by
  have hg:ExteriorAlgebra.map (actualPortNativeShapeRealCut432 N a S d).valᵀ.toLin'
      (actualPortGrassGen432 (x,i,c))=∑j:Tx N (Fin 3),
      (actualPortNativeShapeRealCut432 N a S d).valᵀ j (x,i,c) • actualPortGrassGen432 j:=by
    exact actualPortGrassMapGen432 (actualPortNativeShapeRealCut432 N a S d).valᵀ (x,i,c)
  rw [hg,actualPortTargetProperShapeSelectedEntry432]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.transpose_apply,jump_apply]
  by_cases h:(Tofu a N) x=j.1
  · simp [h,Matrix.smul_apply,Matrix.kronecker_apply,mul_assoc]
  · have h':a.mills N x≠j.1:=h
    simp [h,h']
end
end Paper
#print axioms Paper.actualPortTargetProperShapeGen432
