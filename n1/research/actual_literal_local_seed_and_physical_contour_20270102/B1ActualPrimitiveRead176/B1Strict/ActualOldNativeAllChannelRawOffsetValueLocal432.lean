import ActualOldNativeQbarSignedValueRead432
import ActualOldNativeRegisteredPullValueLocal432
/-! Exact actual all-H raw affine offset value locality on the same
original copied fine field, actual signed coarse V, literal Qbar and
true transported carry. No background numeric f or new Q fit. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFrameCompletedProjector851
 XuGap.ActualReplicaPlaquette851 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualPhysicalFlatSymbolEntry851
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
 XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeCanonicalLiftPath851
 XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowsBuild851 XuGap.ActualNativeCurvatureChord851
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {N M:ℕ+}
local instance b1RawOffsetValueN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1RawOffsetValueM:NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1RawOffsetValueNE:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "IR"=>ActualOldNativeAllChannelInputRow432 N M

def actualOldNativeRawOffsetEallCoarseValueReads432(cut:ℕ)(rr:IR):Finset (Link M.val):=
  match rr.2 with
  | .inl (f,i,c)=>actualOldNativeCopiedSignedCoarseReadSet432 step.L rr.1 (actualOldNativeRegisteredSecondaryReadSet432 cut f)
  | .inr (e,c)=>insert (actualOldNativeAffineSignedStored432 rr.1 e)
      (actualOldNativeQbarSignedCoarseValueReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rr.1 e)

def actualOldNativeRawOffsetCoarseValueReads432(cut:ℕ)(Ds:ℝ)(rr:IR):Finset (Link M.val):=
  actualOldNativeRawOffsetEallCoarseValueReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn cut rr∪
  actualOldNativeCopiedSignedCoarseReadSet432 step.L rr.1 (actualOldNativeRegisteredPullFineReadSet432 step cut rr.2)∪
  (actualOldNativeRegisteredPullCoarseReadSet432 step cut Ds rr.2).image (actualOldNativeAffineSignedStored432 rr.1)

variable (V W:Config M.val)(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "S"=>actualOldDiagonalHistory432 steps

local notation "Xv" h=>(registeredOrdinaryInput S step row v (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h) (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h) (actualOldNativeAffineSignedField432 V h) (actualOldNativeAffineSignedField432 (rawPredictor432 G (centeredReplica (n:=N.val) step.L V) a b hδQ) h) cut)
local notation "Xw" h=>(registeredOrdinaryInput S step row v (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L W) h) (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L W) h) (actualOldNativeAffineSignedField432 W h) (actualOldNativeAffineSignedField432 (rawPredictor432 G (centeredReplica (n:=N.val) step.L W) a b hδQ) h) cut)
local notation "rawFV"=>(actualOldNativeAllChannelRawOffset432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v V cut)
local notation "rawFW"=>(actualOldNativeAllChannelRawOffset432 (hNM:=hNM) T W axialDecode member decode δF δQ Cn a b hδQ steps row v W cut)

theorem actualOldNativeAllChannelRawOffsetEallValueLocal432(rr:IR)
    (hRead:∀l∈actualOldNativeRawOffsetEallCoarseValueReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn cut rr,V l=W l):
    eAll (Xv (Prod.fst rr)).eval rr.2=eAll (Xw (Prod.fst rr)).eval rr.2:=by
  rcases rr with ⟨h,rr⟩
  rcases rr with ⟨f,i,c⟩|⟨e,c⟩
  · exact (actualOldNativeRegisteredFineValueLocal432 S step row v (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h) (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L W) h) (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h) (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L W) h)
      (actualOldNativeAffineSignedField432 V h) (actualOldNativeAffineSignedField432 W h) (actualOldNativeAffineSignedField432 (rawPredictor432 G (centeredReplica (n:=N.val) step.L V) a b hδQ) h) (actualOldNativeAffineSignedField432 (rawPredictor432 G (centeredReplica (n:=N.val) step.L W) a b hδQ) h) cut f i c
      (actualOldNativeCopiedSignedValueRead432 step.L h _ V W hRead)).1
  · have hQ:=actualOldNativeQbarSignedValueRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ V W h e
      (fun l hl=>hRead l (Finset.mem_insert_of_mem hl))
    have hW:actualOldNativeAffineSignedField432 V h e=actualOldNativeAffineSignedField432 W h e:=by
      unfold actualOldNativeAffineSignedField432
      rw [hRead _ (Finset.mem_insert_self _ _)]
    change Real.sqrt step.κ*curvature ((actualOldNativeAffineSignedField432 V h e)*(actualOldNativeAffineSignedField432 (rawPredictor432 G (centeredReplica (n:=N.val) step.L V) a b hδQ) h e)⁻¹) c=
      Real.sqrt step.κ*curvature ((actualOldNativeAffineSignedField432 W h e)*(actualOldNativeAffineSignedField432 (rawPredictor432 G (centeredReplica (n:=N.val) step.L W) a b hδQ) h e)⁻¹) c
    rw [hW,hQ]

theorem actualOldNativeAllChannelRawOffsetValueLocal432(rr:IR)(Ds:ℝ)
    (ht:0<v.tc)(hs:0<v.rsel)(hdelay:v.rsel*Real.log (2/v.tc)≤Ds)
    (hRead:∀l∈actualOldNativeRawOffsetCoarseValueReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn cut Ds rr,V l=W l):
    rawFV rr=rawFW rr:=by
  have he:=actualOldNativeAllChannelRawOffsetEallValueLocal432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ V W steps row v cut rr
    (fun l hl=>hRead l (Finset.mem_union_left _ (Finset.mem_union_left _ hl)))
  have hp:=actualOldNativeRegisteredPullValueLocal432 S step row v (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) rr.1) (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L W) rr.1) (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) rr.1) (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L W) rr.1)
    (actualOldNativeAffineSignedField432 V rr.1) (actualOldNativeAffineSignedField432 W rr.1) (actualOldNativeAffineSignedField432 (rawPredictor432 G (centeredReplica (n:=N.val) step.L V) a b hδQ) rr.1) (actualOldNativeAffineSignedField432 (rawPredictor432 G (centeredReplica (n:=N.val) step.L W) a b hδQ) rr.1) cut Ds rr.2 ht hs hdelay
    (actualOldNativeCopiedSignedValueRead432 step.L rr.1 _ V W (fun l hl=>hRead l (Finset.mem_union_left _ (Finset.mem_union_right _ hl))))
    (actualOldNativeSignedValueRead432 rr.1 _ V W (fun l hl=>hRead l (Finset.mem_union_right _ hl)))
  rcases rr with ⟨h,rr⟩
  cases rr with
  | inl f=>
    change Real.sqrt (1/384:ℝ)*(eAll (Xv h).eval (.inl f)-pull (Xv h).eval (.inl f))=
      Real.sqrt (1/384:ℝ)*(eAll (Xw h).eval (.inl f)-pull (Xw h).eval (.inl f))
    rw [he,hp]
  | inr e=>
    change Real.sqrt (1/384:ℝ)*(eAll (Xv h).eval (.inr e)-pull (Xv h).eval (.inr e))=
      Real.sqrt (1/384:ℝ)*(eAll (Xw h).eval (.inr e)-pull (Xw h).eval (.inr e))
    rw [he,hp]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelRawOffsetEallValueLocal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelRawOffsetValueLocal432
