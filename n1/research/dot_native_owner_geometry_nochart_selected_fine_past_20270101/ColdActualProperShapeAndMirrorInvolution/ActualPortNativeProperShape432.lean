import YM.CF.Scroll.Verge
import YM.CF.Spire.Eager
import ActualPortTargetMatrixCFC432
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
/-! Authentic original Scroll proper signed shape covariance of
the actual doubled Wilson frame, with actual AP wind in mealU.
Translation and pi turn are genuine native shape/spin objects.
CFC transport at massless and heat kernels is a separate receiver.
No fitted mark or continuum shift asserted. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.Fock YM.CF.SU YM.Lattice Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Kronecker
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 900000
variable {N:Side}

def actualPortNativePiTurnSpin432 (a b:Axis):UNI SpinIdx :=
  (⟨Mir.pin b,Mir.pin_U b⟩:UNI SpinIdx)*(⟨Mir.pin a,Mir.pin_U a⟩:UNI SpinIdx)

theorem actualPortNativePiTurnJet432 (a b:Axis):
    JetS ((Signed.mirror a)*(Signed.mirror b)) false false (actualPortNativePiTurnSpin432 a b):=by
  exact Spire.jet_add false true true _ _ _ _ (mirrorX a) (mirrorX b)

theorem actualPortNativeProperShapeHermitian432(a:Shape)(S:UNI SpinIdx)(h:JetS a.s false false S)
    (U:Bkg (More N)):
    twist (mealU a S inert N) (frame matter (links U) (anticut N)).H=
      (frame matter (links (stir inert a U)) (anticut N)).H:=by
  simpa [sings,windX,hush] using (Scroll.shutH a S inert h U)

theorem actualPortNativeProperShapeGrading432(a:Shape)(S:UNI SpinIdx)(h:JetS a.s false false S):
    twist (mealU a S inert N) (spin N Slot grading)=spin N Slot grading:=by
  have hg:twist S grading=grading:=by simpa [sings,windX,hush] using h.grade
  simpa [sings,windX,hg] using (Scroll.swivel a S inert N grading)

theorem actualPortNativeProperShapeOverlap432(a:Shape)(S:UNI SpinIdx)(h:JetS a.s false false S)
    (U:Bkg (More N))(hU:Safe (frame matter (links U) (anticut N)).H):
    twist (mealU a S inert N) (frame matter (links U) (anticut N)).overlap=
      (frame matter (links (stir inert a U)) (anticut N)).overlap:=by
  unfold WilsonFrame.overlap
  simp only [map_smul,map_add,map_one,map_mul]
  rw [actualPortColorChangePolar432 _ _ hU,actualPortNativeProperShapeHermitian432 a S h U]
  change (1/2:ℝ) • (1+twist (mealU a S inert N) (spin N Slot grading)*_) =_
  rw [actualPortNativeProperShapeGrading432 (N:=N) a S h]
  rfl

theorem actualPortNativeTranslateHermitian432(t:Cover)(U:Bkg (More N)):
    twist (mealU (⟨1,t⟩:Shape) (1:UNI SpinIdx) inert N) (frame matter (links U) (anticut N)).H=
      (frame matter (links (stir inert (⟨1,t⟩:Shape) U)) (anticut N)).H:=
  actualPortNativeProperShapeHermitian432 _ _ calmSX U

theorem actualPortNativePiTurnHermitian432(i j:Axis)(t:Cover)(U:Bkg (More N)):
    twist (mealU (⟨Signed.mirror i*Signed.mirror j,t⟩:Shape) (actualPortNativePiTurnSpin432 i j) inert N)
      (frame matter (links U) (anticut N)).H=
      (frame matter (links (stir inert (⟨Signed.mirror i*Signed.mirror j,t⟩:Shape) U)) (anticut N)).H:=
  actualPortNativeProperShapeHermitian432 _ _ (actualPortNativePiTurnJet432 i j) U

end
end Paper
#print axioms Paper.actualPortNativePiTurnJet432
#print axioms Paper.actualPortNativeProperShapeHermitian432
#print axioms Paper.actualPortNativeProperShapeGrading432
#print axioms Paper.actualPortNativeProperShapeOverlap432
#print axioms Paper.actualPortNativeTranslateHermitian432
#print axioms Paper.actualPortNativePiTurnHermitian432
