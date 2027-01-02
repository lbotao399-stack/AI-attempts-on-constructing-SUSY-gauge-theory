import ActualPortTargetProperShapeGenerator432
import ActualPortAuxPhysicalMassCoeffScale432
/-! Literal physical local coefficient matrix of the selected proper
shape on the same actual AP seam. One actual site Tofu a x, same
spin/color block, two endpoint seam signs and original payA. No
independent local phase. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.Fock YM.Lattice Matrix Finset
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 800000
variable {N:Side}[LinearOrder (AuxTx432 N)]
def actualPortShapeLocalFactor432(a:Shape)(d x:Site N):ℂ:=
  actualPortSeamSiteSign432 d x*a.payA x*actualPortSeamSiteSign432 d ((Tofu a N) x)
def actualPortShapeLocalMatrix432(a:Shape)(S:UNI SpinIdx)(d x:Site N):Op ActualPortLocalIndex432:=
  actualPortShapeLocalFactor432 a d x • (S.val ⊗ₖ (1:Op (Fin 3)))
theorem actualPortShapeLocalFactorSquare432(a:Shape)(d x:Site N):
    actualPortShapeLocalFactor432 a d x*actualPortShapeLocalFactor432 a d x=1:=by
  unfold actualPortShapeLocalFactor432
  calc
    _=(actualPortSeamSiteSign432 d x*actualPortSeamSiteSign432 d x)*(a.payA x*a.payA x)*
      (actualPortSeamSiteSign432 d ((Tofu a N) x)*actualPortSeamSiteSign432 d ((Tofu a N) x)):=by ring
    _=1:=by rw [actualPortSeamSiteSignSquare432,a.reflex,actualPortSeamSiteSignSquare432];ring

theorem actualPortShapeLocalGenerator432(a:Shape)(S:UNI SpinIdx)(d x:Site N)(p:ActualPortLocalIndex432):
    ExteriorAlgebra.map (actualPortNativeShapeRealCut432 N a S d).valᵀ.toLin'
      (actualPortGrassGen432 (x,p.1,p.2))=
      ∑q:ActualPortLocalIndex432,actualPortShapeLocalMatrix432 a S d x p q •
        actualPortGrassGen432 ((Tofu a N) x,q.1,q.2):=by
  rw [actualPortTargetProperShapeGen432]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single ((Tofu a N) x)]
  · apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro c hc
    simp [actualPortShapeLocalMatrix432,actualPortShapeLocalFactor432,Matrix.smul_apply,
      Matrix.kronecker_apply,mul_assoc]
  · intro y hy hne
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro c hc
    have hne':a.mills N x≠y:=Ne.symm hne
    simp [hne']
  · simp
end
end Paper
#print axioms Paper.actualPortShapeLocalFactorSquare432
#print axioms Paper.actualPortShapeLocalGenerator432
