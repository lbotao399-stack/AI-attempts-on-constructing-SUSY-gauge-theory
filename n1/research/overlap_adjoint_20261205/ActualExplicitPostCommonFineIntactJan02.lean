import ActualOriginalMaskFrozenCommonFineJan02
import ActualCorrectedPostIntactRepairJan02

/-! Literal original common-tree/clip field read identity, on a
single actually protected physical link and its true forest route
closures. No global equality between raw, repaired, clipped fields. -/
namespace XuGap.ActualOriginalMaskFrozenCommonFineJan02
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualCommonTreeGauge851 ActualRepairClippedField851 ActualRepairedGaugeFrame851
  ActualReplicaPlaquette851 ActualNativeCurvatureChord851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

theorem actualExplicitUndoTreeIdentityJan02(U:Config n)(F:CommonForest n)(x:Site n)
    (h:∀e∈storedPathRead (F.root x) (F.route x),U e=1):
    undoTree U F x=1:=by
  unfold undoTree
  rw [transport_read_eq U (fun _=>1) _ _ h]
  have h1:∀(y:Site n)(p:List Step),signedTransport (fun _=>1) y p=1:=by
    intro y p
    induction p generalizing y with
    | nil=>rfl
    | cons a p ih=>cases a <;> simp [signedTransport,stepUnit,ih]
  rw [h1,inv_one]

theorem actualExplicitRawColumnIntactLinkJan02(L:ℕ)(W:Config m)(U:Config n)
    (F:CommonForest n)(d0:ℝ)(χ:ℝ→ℝ)(e:Link n)
    (hd:0<d0)(hd1:d0<1)(hχ:∀s,s≤1→χ s=1)
    (hU1:undoTree U F e.1=1)(hU2:undoTree U F (advance e.1 e.2)=1)
    (hclose:chord (U e*(centeredReplica L W e)⁻¹)≤d0):
    rawColumn L W U F d0 χ e=U e:=by
  unfold rawColumn repairedFine gaugeFrame
  rw [hU1,hU2]
  simp only [inv_one,one_mul,mul_one]
  exact clippedFieldUnchanged U (centeredReplica L W) d0 hd hd1 χ hχ e hclose

theorem actualExplicitMaskFrozenIntactLinkJan02(L:ℕ)(W:Config m)(U V:Config n)
    (assigned:Finset (Link n))(F:CommonForest n)(d0:ℝ)(χ:ℝ→ℝ)(e:Link n)
    (hd:0<d0)(hd1:d0<1)(hχ:∀s,s≤1→χ s=1)
    (hU1:undoTree U F e.1=1)(hU2:undoTree U F (advance e.1 e.2)=1)
    (hV1:undoTree (frozenHybrid assigned U V) F e.1=1)
    (hV2:undoTree (frozenHybrid assigned U V) F (advance e.1 e.2)=1)
    (hRepair:e∈assigned→V e=U e)
    (hclose:chord (U e*(centeredReplica L W e)⁻¹)≤d0):
    maskFrozenFine L W U V assigned F d0 χ e=U e:=by
  have hV:frozenHybrid assigned U V e=U e:=by
    by_cases he:e∈assigned
    · simp [frozenHybrid,he,hRepair he]
    · simp [frozenHybrid,he]
  rw [maskFrozenFine,commonFine_exact]
  unfold gaugeFrame
  rw [hU1,hU2]
  simp only [inv_one,one_mul,mul_one]
  unfold clippedField
  change compactClip (_*(centeredReplica L W e)⁻¹) d0 χ*centeredReplica L W e=_
  simp [gaugeFrame,hV1,hV2,hV,compactClipSmall _ d0 hd hd1 χ hχ hclose]

end
end XuGap.ActualOriginalMaskFrozenCommonFineJan02
