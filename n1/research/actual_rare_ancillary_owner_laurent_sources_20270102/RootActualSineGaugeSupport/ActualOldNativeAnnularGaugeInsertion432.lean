import ActualOldNativeSignedInputInsertionCore432
import ActualOldLocalGaugeStoredTransportCore432
import ActualOldFrameExpGauge432
import ActualOldFramePathMatrixGauge432
import ActualOldNativePhysicalInputInsertion432
import ActualOldFrameExpGroupCore432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
/-- The true stored fine insertion commutes with the actual local gauge
after rotating the original tangent at its stored tail. Exact physical
group equality, no relinearization of the original derivative. -/
theorem actualOldNativeAnnularGaugeInsertion432(g:Site n→SU2)(U:Config n)(w:ActualFrameInput n):
    actualOldLocalGaugeField432 g (actualOldPhysicalInsertedField432 U w)=
      actualOldPhysicalInsertedField432 (actualOldLocalGaugeField432 g U) (actualOldFrameInputGauge432 g w):=by
  funext e
  let v:Fin 3→ℝ:=fun c=>w (e,c)
  have he:actualFrameExpGroup (actualOldRootColorRotate432 (g e.1) v)=
      g e.1*actualFrameExpGroup v*(g e.1)⁻¹:=by
    exact actualOldNativeFrameExpGroupGauge432 (g e.1) v
  change g e.1*(actualFrameExpGroup v*U e)*(g (advance e.1 e.2))⁻¹=
    actualFrameExpGroup (actualOldRootColorRotate432 (g e.1) v)*
      (g e.1*U e*(g (advance e.1 e.2))⁻¹)
  rw [he]
  group
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularGaugeInsertion432
