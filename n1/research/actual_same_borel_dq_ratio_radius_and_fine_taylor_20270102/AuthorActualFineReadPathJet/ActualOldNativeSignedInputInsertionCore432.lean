import ActualOldNativeAffineSignedWeakGauge432
import ActualOldNativePhysicalInputInsertion432
import ActualOldFrameExpGauge432
import Mathlib.Topology.Algebra.Module.FiniteDimension
/-! Exact original signed copied left-link insertion. A reversed stored read
uses the inverse actual base link and the negative adjoint action, not an
independently selected direction. This is a fixed real linear map at the
current original field and applies to every finite ordered mark step. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
theorem actualOldNativeFrameExpGroupGauge432(u:SU2)(v:Fin 3→ℝ):
    actualFrameExpGroup (actualOldRootColorRotate432 u v)=u*actualFrameExpGroup v*u⁻¹:=by
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental (actualFrameExpGroup (actualOldRootColorRotate432 u v))=
    fundamental (u*actualFrameExpGroup v*u⁻¹)
  simp only [fund_mul,actualFrameExpGroupMatrix]
  exact actualOldFrameExpGauge432 u v

def actualOldNativeSignedFrameInput432(U:Config n)(h:ActualOldNativeAffineChannel432)
    (a:ActualFrameInput n):ActualFrameInput n:=
  fun q=>let e:=actualOldNativeAffineSignedStored432 h q.1
    if h.2 q.1.2 then a (e,q.2) else
      actualOldRootColorRotate432 (U e)⁻¹ (fun c=>-a (e,c)) q.2

theorem actualOldNativeSignedInputInsertion432(U:Config n)(h:ActualOldNativeAffineChannel432)
    (a:ActualFrameInput n):
    actualOldNativeAffineSignedField432 (actualOldPhysicalInsertedField432 U a) h =
      actualOldPhysicalInsertedField432 (actualOldNativeAffineSignedField432 U h)
        (actualOldNativeSignedFrameInput432 U h a):=by
  funext e
  by_cases he:h.2 e.2=true
  · simp [actualOldNativeAffineSignedField432,actualOldPhysicalInsertedField432,
      actualOldNativeSignedFrameInput432,he]
  · have hf:h.2 e.2=false:=Bool.eq_false_of_not_eq_true he
    simp only [actualOldNativeAffineSignedField432,actualOldPhysicalInsertedField432,
      actualOldNativeSignedFrameInput432,hf,Bool.false_eq_true,if_false]
    rw [actualOldNativeFrameExpGroupGauge432,actualOldFrameExpGroupNegInv432]
    simp [mul_inv_rev,mul_assoc]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFrameExpGroupGauge432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedInputInsertion432
