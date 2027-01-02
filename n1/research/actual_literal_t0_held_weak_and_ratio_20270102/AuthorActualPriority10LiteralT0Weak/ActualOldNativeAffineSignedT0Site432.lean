import ActualOldNativeAffineSignedT0Path432
import ActualOldNativeRawGaugeGeometry432
import ActualOldNativeSignedFineCenter432
import ActualOldNativeLiteralT0RawGeometry432

/-! Signed original centered fine center and the full literal T0 site
labels, pair and root path reads. Only exact spatial geometry and raw
path transports; no assertion about selected minimizers yet. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualFrameCompletedProjector851
noncomputable section
set_option maxHeartbeats 1000000

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "I" => ActualOldNativeT0Label432 step.L step.J
local notation "BB" => ActualOldNativeT0BondTag432 step.L step.J
local instance : Nonempty BB:=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (order:Site M.val→FrameOrder)(δF δQ Cn:ℝ)
local notation "G" => actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) order 0 δF δQ Cn
variable (h:ActualOldNativeAffineChannel432)
local notation "E" => actualOldNativeAffineSignedT0Label432 step.L step.J h

theorem actualOldNativeAffineSignedT0Site432(y:Site M.val)(u:I):
    actualOldNativeAffineSignedSite432 h ((G).site y u)=
      (G).site (actualOldNativeAffineSignedSite432 h y) (E u):=by
  change actualOldNativeAffineSignedSite432 h
    (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (actualOldNativeT0Lift432 step.L step.J u)))=
    endSigned (fineCenter step.L step.hL hNM (actualOldNativeAffineSignedSite432 h y))
      (canonicalRoute (actualOldNativeT0Lift432 step.L step.J (E u)))
  rw [←actualOrderedRouteEndpoint _ (Equiv.refl _),
    actualOldNativeAffineSignedEndPath432,actualOldNativeSignedFineCenter432,
    actualOldNativeAffineSignedOrderedRoute432,actualOrderedRouteEndpoint,
    actualOldNativeAffineSignedT0LabelLift432]

theorem actualOldNativeAffineSignedLiftSub432(z w:LiftVector):
    actualOldNativeAffineSignedLift432 h (z-w)=
      actualOldNativeAffineSignedLift432 h z-actualOldNativeAffineSignedLift432 h w:=by
  funext i
  unfold actualOldNativeAffineSignedLift432
  cases hh:h.2 (h.1.symm i) <;> simp [hh,Pi.sub_apply] <;> ring

theorem actualOldNativeAffineSignedT0Pair432(U:Config N.val)(y:Site M.val)(u v:I)(o:FrameOrder):
    rawPair432 G (actualOldNativeAffineSignedField432 U h) y u v o=
      rawPair432 G U (actualOldNativeAffineSignedSite432 h y) (E u) (E v) (o.trans h.1):=by
  unfold rawPair432
  rw [actualOldNativeAffineSignedTransportPath432,actualOldNativeAffineSignedT0Site432]
  congr 1
  change (actualOrderedLiftRoute o (actualOldNativeT0Lift432 step.L step.J v-
    actualOldNativeT0Lift432 step.L step.J u)).map (actualOldNativeAffineSignedStep432 h)=
    actualOrderedLiftRoute (o.trans h.1) (actualOldNativeT0Lift432 step.L step.J (E v)-
    actualOldNativeT0Lift432 step.L step.J (E u))
  rw [actualOldNativeAffineSignedOrderedRoute432,actualOldNativeAffineSignedLiftSub432,
    actualOldNativeAffineSignedT0LabelLift432,actualOldNativeAffineSignedT0LabelLift432]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedT0Site432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedT0Pair432
