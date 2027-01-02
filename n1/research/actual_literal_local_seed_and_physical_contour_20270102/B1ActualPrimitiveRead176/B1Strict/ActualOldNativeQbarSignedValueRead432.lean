import ActualOldNativeCopiedSignedValueRead432
import ActualOldNativeRawFullBondLikelihoodReadLocal432
/-! Original same idH copied Qbar predictor read at a true signed stored
coarse link. Full all-state raw physical roster, no successful-branch
premise for the value. Actual fixed raw Q never independently fitted. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851
 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOldReverseRawTaggedPredictor432
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
noncomputable section
variable {N M:ℕ+}
local instance b1QbarValueN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1QbarValueM:NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1QbarValueNE:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Qbar" V=>rawPredictor432 G (centeredReplica (n:=N.val) step.L V) a b hδQ

def actualOldNativeQbarSignedCoarseValueReads432(h:H)(e:Link M.val):Finset (Link M.val):=
  (actualOldNativeRawFullBondReads432 G (actualOldNativeAffineSignedStored432 h e)).image
    (fun p=>(physicalParent (m:=M.val) step.L p.1,p.2))

theorem actualOldNativeQbarSignedValueRead432(V W:Config M.val)(h:H)(e:Link M.val)
    (hr:∀l∈actualOldNativeQbarSignedCoarseValueReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn h e,V l=W l):
    actualOldNativeAffineSignedField432 (Qbar V) h e=actualOldNativeAffineSignedField432 (Qbar W) h e:=by
  have hcopy:∀l∈actualOldNativeRawFullBondReads432 G (actualOldNativeAffineSignedStored432 h e),
      centeredReplica step.L V l=centeredReplica step.L W l:=by
    intro l hl
    unfold centeredReplica
    rw [hr _ (Finset.mem_image.mpr ⟨l,hl,rfl⟩)]
  have hQ:=actualOldNativeRawFullPredictorLocal432 G (centeredReplica step.L V) (centeredReplica step.L W) a b hδQ
    (actualOldNativeAffineSignedStored432 h e) hcopy
  unfold actualOldNativeAffineSignedField432
  rw [hQ]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeQbarSignedValueRead432
