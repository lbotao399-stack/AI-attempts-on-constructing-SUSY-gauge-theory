import ActualCorrectedPostCompactLogEndpointJan02
import ActualCorrectedPostIntactRepairJan02
import ActualOldFrameExpGauge432

/-! Literal radial endpoint is actual axial gauge on its declared
numeric argument links. No claim of equality to the physical
field outside that hull. Source-only pending native replay. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.ExplicitRawC234Jan02
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualReplicaParent851
  XuGap.ActualReplicaPlaquette851
open scoped Matrix BigOperators
noncomputable section
variable {N M:ℕ+}{I RR:Type}[Fintype I][DecidableEq I][Fintype RR]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (h:ActualOldOccupiedShortAxialHull432 N M)(L:ℕ)(V:Config M.val)

theorem actualExplicitPostCoarseEndpointAtJan02(e:Link M.val)(he:e∈h.coarse)
    (hc:chord (actualCOuterCoarseGroup h V e)<1):
    actualCorrectedPostRadialCoarseJan02 h V 1 e=actualCOuterCoarseGroup h V e:=by
  simp [actualCorrectedPostRadialCoarseJan02,he,actualCOuterCoarseLog,
    actualCorrectedProtectedLogEndpointJan02 _ hc]

theorem actualExplicitPostExpGroupGaugeJan02(g:SU2)(v:Fin 3→ℝ):
    actualFrameExpGroup (actualOldRootColorRotate432 g v)=
      g*actualFrameExpGroup v*g⁻¹:=by
  apply Subtype.ext
  change fundamental (actualFrameExpGroup (actualOldRootColorRotate432 g v))=
    fundamental (g*actualFrameExpGroup v*g⁻¹)
  rw [actualFrameExpGroupMatrix,actualOldFrameExpGauge432]
  simp [fundamental_mul,actualFrameExpGroupMatrix]

theorem actualExplicitPostFineEndpointAtJan02(z:A.used→ℝ)(hNM:N.val=L*M.val)
    (e:Link N.val)(he:e∈h.fine)(hnofrozen:A.frozen e=false)
    (hcopy:A.Ubar e=centeredReplica L V e)
    (hc:∀q∈h.coarse,chord (actualCOuterCoarseGroup h V q)<1)
    (hCross:∀q∈h.fine,crosses L q.1 q.2→
      (physicalParent (m:=M.val) L q.1,q.2)∈h.coarse):
    actualCorrectedPostRadialFineJan02 A h L V z 1 e=
      gaugeFrame (fun x=>actualCOuterFrame h V (physicalParent L x)) (A.rawNative z) e:=by
  let g:=actualCOuterFrame h V
  let E:=actualFrameExpGroup (fun c=>actualCOuterHeldA A z (e,c))
  have hraw:A.rawNative z e=E*centeredReplica L V e:=
    actualCOuterRaw_link A L V z e hnofrozen hcopy
  have hc0:centeredReplica (n:=N.val) L
      (actualCorrectedPostRadialCoarseJan02 h V 1) e=
      centeredReplica (n:=N.val) L (gaugeFrame g V) e:=by
    unfold centeredReplica
    split
    · rename_i hx
      exact actualExplicitPostCoarseEndpointAtJan02 h V _ (hCross e he hx)
        (hc _ (hCross e he hx))
    · rfl
  have hcop:=actualOldNativeCopyCommonFrame432 L hNM V g e
  unfold actualCorrectedPostRadialFineJan02
  simp only [he,if_true,one_mul]
  change actualFrameExpGroup
    (actualOldRootColorRotate432 (g (physicalParent L e.1))
      (fun c=>actualCOuterHeldA A z (e,c)))*_ = _
  rw [actualExplicitPostExpGroupGaugeJan02,hc0,←hcop,hraw]
  unfold gaugeFrame E
  group

end
end Step17Source.Occupied.Marked
