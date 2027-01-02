import ActualOldNativeAllChannelRawOffsetValueLocal432
import ActualOldNativeRegisteredPullReadRadius432
/-! Actual complete original raw affine offset primitive field-read
radius, including original idH Qbar all-state reads, full signed
transported pull and coarse retained guard. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualReplicaPlaquette851
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section
variable {N M:ℕ+}
local instance b1OffsetRadiusN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1OffsetRadiusM:NeZero M.val:=⟨M.ne_zero⟩
local instance b1OffsetRadiusMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "IR"=>ActualOldNativeAllChannelInputRow432 N M
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1OffsetRadiusNE:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "y"=>actualOldNativeAllChannelRowAnchor432 N M step.L

def actualOldNativeRawOffsetPhysicalValueRadius432(step:ActualOrdinaryHistoryStep)(cut P:ℕ)(Ds:ℝ):ℝ:=
  max (max ((cut+2:ℝ)/step.L+1) ((2*((step.L+8*P)/step.L)+3:ℕ)+1))
    (((cut/step.L:ℕ):ℝ)+1+max ((cut/step.L:ℕ):ℝ) Ds+2)

theorem actualOldNativeRawOffsetEallReadRadius432(cut P:ℕ)(hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))(rr:IR)(e:Link M.val)
    (he:e∈actualOldNativeRawOffsetEallCoarseValueReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn cut rr):
    dist (y rr) (toNativeSite e.1)≤max ((cut+2:ℝ)/step.L+1) ((2*((step.L+8*P)/step.L)+3:ℕ)+1):=by
  classical
  rcases rr with ⟨h,rr⟩
  rcases rr with ⟨f,i,c⟩|⟨z,c⟩
  · change e∈actualOldNativeCopiedSignedCoarseReadSet432 step.L h (actualOldNativeRegisteredSecondaryReadSet432 cut f) at he
    obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp he
    have hr:=actualOldNativeSignedCopiedStoredReadRadius432 step hNM h f.1 l (cut+1)
      (actualOldNativeRegisteredSecondaryReadRadius432 cut f l hl)
    have hQ:dist (y (h,Sum.inl (f,i,c))) (toNativeSite (physicalParent (m:=M.val) step.L (actualOldNativeAffineSignedStored432 h l).1))≤(cut+2:ℝ)/step.L+1:=by
      change dist (nativeCenteredParent step.L (actualOldNativeAffineSignedSite432 h f.1)) (toNativeSite (physicalParent (m:=M.val) step.L (actualOldNativeAffineSignedStored432 h l).1))≤_
      convert hr using 1 <;> push_cast <;> ring
    exact hQ.trans (le_max_left _ _)
  · change e∈insert (actualOldNativeAffineSignedStored432 h z)
      (actualOldNativeQbarSignedCoarseValueReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn h z) at he
    rcases Finset.mem_insert.mp he with rfl|he
    · have hle:(1:ℝ)≤((2*((step.L+8*P)/step.L)+3:ℕ):ℝ)+1:=by
        have hh:0≤((2*((step.L+8*P)/step.L)+3:ℕ):ℝ):=by positivity
        linarith
      exact (actualOldNativeSignedNoiseStoredTailNear432 h z).trans (hle.trans (le_max_right _ _))
    · obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp he
      let z':=actualOldNativeAffineSignedStored432 h z
      have hR:nativeSupDist (toNativeSite z'.1) (nativeCenteredParent (m:=M.val) step.L l.1)≤2*((step.L+8*P)/step.L)+3:=
        (Finset.mem_filter.mp ((actualOldNativeSharedRawFullReadRadius432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn z' P (hLift idH)).2 hl)).2
      have hpar:toNativeSite (physicalParent (m:=M.val) step.L l.1)=nativeCenteredParent step.L l.1:=by funext i;exact fromNativeSiteCoord _ i
      have hr:dist (toNativeSite z'.1) (toNativeSite (physicalParent (m:=M.val) step.L l.1))≤((2*((step.L+8*P)/step.L)+3:ℕ):ℝ):=by
        rw [hpar]
        change (nativeSupDist _ _:ℝ)≤_;exact_mod_cast hR
      have hh:dist (toNativeSite (actualOldNativeAffineSignedSite432 h z.1))
          (toNativeSite (physicalParent (m:=M.val) step.L l.1))≤((2*((step.L+8*P)/step.L)+3:ℕ):ℝ)+1:=
        (dist_triangle _ (toNativeSite z'.1) _).trans ((add_le_add (actualOldNativeSignedNoiseStoredTailNear432 h z) hr).trans_eq (by ring))
      exact hh.trans (le_max_right _ _)

theorem actualOldNativeRawOffsetCoarseValueReadRadius432(cut P:ℕ)(Ds:ℝ)(hOdd:step.L%2=1)
    (hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))(rr:IR)(e:Link M.val)
    (he:e∈actualOldNativeRawOffsetCoarseValueReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn cut Ds rr):
    dist (y rr) (toNativeSite e.1)≤actualOldNativeRawOffsetPhysicalValueRadius432 step cut P Ds:=by
  rcases Finset.mem_union.mp he with he|he
  · rcases Finset.mem_union.mp he with he|he
    · exact (actualOldNativeRawOffsetEallReadRadius432 (hNM:=hNM) T axialDecode member decode δF δQ Cn cut P hLift rr e he).trans (le_max_left _ _)
    · have hh:=actualOldNativeRegisteredPullFineSignedReadRadius432 step hNM cut rr e he
      exact hh.trans ((by gcongr <;>norm_num : (cut+1:ℝ)/step.L+1≤(cut+2:ℝ)/step.L+1).trans ((le_max_left _ _).trans (le_max_left _ _)))
  · exact (actualOldNativeRegisteredPullCoarseSignedReadRadius432 step hNM hOdd cut Ds rr e he).trans (le_max_right _ _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawOffsetEallReadRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawOffsetCoarseValueReadRadius432
