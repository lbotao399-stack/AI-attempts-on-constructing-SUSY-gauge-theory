import ActualOldNativeCopiedSignedValueRead432
import ActualOldNativeSignedDFCoarseReadLocality432
import ActualOldNativeSignedDQFullCoarseReadLocal432
import ActualOldNativeRegisteredSecondaryValueLocal432
/-! Exact actual all-H raw affine L entry determining read set. Fine
primary true signed DF, secondary original transported ell over all
cut reached faces, noise direct same-Borel DQ with complete original
raw predictor reads, including true signed copied column correction. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFrameCompletedProjector851
 XuGap.ActualReplicaPlaquette851 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualPhysicalFlatSymbolEntry851
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
 XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators Topology ContDiff
open Filter
noncomputable section
set_option maxHeartbeats 2000000
variable {N M:ℕ+}
local instance b1RawLValueN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1RawLValueM:NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1RawLValueTag:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G" h=>(actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn)

local notation "IR"=>ActualOldNativeAllChannelInputRow432 N M
local notation "Col"=>ActualOldDirectCol432 N

def actualOldNativeRawLCoarseValueReads432(cut:ℕ)(rr:IR)(q:Col):Finset (Link M.val):=by
  classical
  exact match rr.2 with
  | .inl (f,i,c)=>if i=0 then actualOldNativeSignedDFCoarseReads432 step rr.1 f else
      actualOldNativeCopiedSignedCoarseReadSet432 step.L rr.1 (actualOldNativeCutCanonicalPathReads432 cut f.1)∪
      (Finset.univ.filter (fun u:RegisteredFace N.val=>u.1∈actualOldNativeCutReachedSites432 cut f.1)).biUnion
       (actualOldNativeSignedDFCoarseReads432 step rr.1)
  | .inr (e,c)=>actualOldNativeSignedDQFullCoarseReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rr.1 e q

variable (V W:Config M.val)(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "rawLV"=>(actualOldNativeAllChannelRawL432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v V cut)
local notation "rawLW"=>(actualOldNativeAllChannelRawL432 (hNM:=hNM) T W axialDecode member decode δF δQ Cn a b hδQ steps row v W cut)

theorem actualOldNativeAllChannelRawLValueLocal432(rr:IR)(q:Col)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hm:∀e:Link M.val,∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(T rr.1).member d)
    (hGood:∀e:Link M.val,∀c:Fin 3,rr.2=.inr (e,c)→∀d:Fin 3,∀ᶠ t:ℝ in 𝓝 0,
      let U:=actualOldPhysicalInsertedField432 (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) rr.1)
        (t•actualOldDirectFrameInput432 N (actualOldNativeAffineSignedStoredInv432 rr.1 q.1,d))
      rawSiteOK432 (G (Prod.fst rr)) U e.1∧rawSiteOK432 (G (Prod.fst rr)) U (advance e.1 e.2)∧rawBondOK432 (G (Prod.fst rr)) U a e)
    (hRead:∀l∈actualOldNativeRawLCoarseValueReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn cut rr q,V l=W l):
    rawLV rr q=rawLW rr q:=by
  classical
  rcases rr with ⟨h,rr⟩
  rcases rr with ⟨f,i,c⟩|⟨e,c⟩
  · by_cases hi:i=0
    · subst i
      change Real.sqrt (1/384:ℝ)*(Real.sqrt row.cdfine*actualOldNativeAllChannelPhysicalDF432 (step:=step) V h f c q)=
        Real.sqrt (1/384:ℝ)*(Real.sqrt row.cdfine*actualOldNativeAllChannelPhysicalDF432 (step:=step) W h f c q)
      rw [actualOldNativeSignedDFCoarseReadLocality432 step V W h f c q (fun l hl=>hRead l (by simpa [actualOldNativeRawLCoarseValueReads432] using hl))]
    · have hp:∀l∈actualOldNativeCopiedSignedCoarseReadSet432 step.L h (actualOldNativeCutCanonicalPathReads432 cut f.1),V l=W l:=
        fun l hl=>hRead l (by simp only [actualOldNativeRawLCoarseValueReads432,hi,if_false];exact Finset.mem_union_left _ hl)
      have hdf(u:RegisteredFace N.val)(hu:u.1∈actualOldNativeCutReachedSites432 cut f.1)(d:Fin 3):
          actualOldNativeAllChannelPhysicalDF432 (step:=step) V h u d q=
          actualOldNativeAllChannelPhysicalDF432 (step:=step) W h u d q:=by
        exact actualOldNativeSignedDFCoarseReadLocality432 step V W h u d q (fun l hl=>hRead l (by
          simp only [actualOldNativeRawLCoarseValueReads432,hi,if_false]
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩,hl⟩)))
      let F:=restrictActualRealMomentum (actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot)
      unfold actualOldNativeAllChannelRawL432
      simp only [hi,if_false]
      apply congrArg (fun s:ℝ=>Real.sqrt (1/384:ℝ)*s)
      apply Finset.sum_congr rfl
      intro u _
      change actualCanonicalGaugeCoefficient F (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h) cut f.1 u.1.1 f.2 u.1.2 c u.2*
          actualOldNativeAllChannelPhysicalDF432 (step:=step) V h u.1 u.2 q=
        actualCanonicalGaugeCoefficient F (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L W) h) cut f.1 u.1.1 f.2 u.1.2 c u.2*
          actualOldNativeAllChannelPhysicalDF432 (step:=step) W h u.1 u.2 q
      by_cases hu:u.1.1∈actualOldNativeCutReachedSites432 cut f.1
      · rw [actualOldNativeCanonicalGaugeValueLocal432 F (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h) (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L W) h) cut f.1 u.1.1 f.2 u.1.2 c u.2
          (actualOldNativeCopiedSignedValueRead432 step.L h _ V W hp),hdf u.1 hu u.2]
      · rw [actualOldNativeCanonicalGaugeOutsideReached432 F (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h) cut f.1 u.1.1 f.2 u.1.2 c u.2 hu,
            actualOldNativeCanonicalGaugeOutsideReached432 F (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L W) h) cut f.1 u.1.1 f.2 u.1.2 c u.2 hu,zero_mul,zero_mul]
  · change Real.sqrt (1/384:ℝ)*(-Real.sqrt step.κ*actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) T V h e c q)=
      Real.sqrt (1/384:ℝ)*(-Real.sqrt step.κ*actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) T W h e c q)
    rw [actualOldNativeSignedDQFullCoarseReadLocal432 (hNM:=hNM) T axialDecode member decode δF δQ Cn V W h e c q a b hδQ
      hδ hsmall (hm e) (hGood e c rfl) (fun l hl=>hRead l (by simpa [actualOldNativeRawLCoarseValueReads432] using hl))]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelRawLValueLocal432
