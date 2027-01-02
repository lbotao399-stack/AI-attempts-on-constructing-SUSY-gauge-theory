import ActualOldReverseRawPredictorSharedLiftGeometry432
import ActualOldReverseRawPredictorCompleteRead432
import ActualOldNativeSharedLiftStageRadius432
import ActualOldNativeParentPathLipschitz432

/-! Exact raw tagged frame and bond predictor input radii
from the ORIGINAL shared physical lift geometry. The full
rawFrameCompleteReads includes every candidate, failed test,
and tag alternative; no selected nonzero pruning. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativePathEdit948 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{I TagA TagB:Type}
  [Fintype I][Nonempty I][DecidableEq I]
  [Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
local notation "P"=>T.sites actualFirstIdentityChannel432
local notation "Lift"=>P.lift
local notation "Box"=>(Fin 4→Fin step.L)
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)
variable (decode:Link M.val→(Fin step.J→Box)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G"=>actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn
local notation "p" x=>nativeCenteredParent (m:=M.val) step.L x
variable (B:ℕ)(hB:∀i μ,|Lift i μ|≤(B:ℤ))

private theorem rawLiftLen(i:I):(canonicalRoute (Lift i)).length≤4*B:=by
  rw [canonicalRoute_length]
  calc
    _≤∑μ:Fin 4,B:=Finset.sum_le_sum (fun μ _=>by
      have h:=hB i μ
      rw [←Int.natCast_natAbs] at h
      exact_mod_cast h)
    _=_:=by simp

private theorem rawPairLen(i j:I)(o:FrameOrder):
    (actualOrderedLiftRoute o (Lift j-Lift i)).length≤8*B:=by
  rw [actualOldOrderedLiftRouteLenEq432,canonicalRoute_length]
  calc
    _≤∑μ:Fin 4,2*B:=Finset.sum_le_sum (fun μ _=>by
      have h1:=abs_le.mp (hB i μ)
      have h2:=abs_le.mp (hB j μ)
      have h:|(Lift j-Lift i) μ|≤(2:ℤ)*B:=by
        change |Lift j μ-Lift i μ|≤_
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      rw [←Int.natCast_natAbs] at h
      exact_mod_cast h)
    _=_:=by simp;ring

private theorem rawRootLen(i:I)(o:FrameOrder):
    (actualOrderedLiftRoute o (Lift i)).length≤4*B:=by
  rw [actualOldOrderedLiftRouteLenEq432]
  exact rawLiftLen T B hB i

private theorem rawParentSite(y:Site M.val)(i:I):
    dist (toNativeSite y) (p (G.site y i))≤(4*B:ℕ):=by
  have hc:p (fineCenter step.L step.hL hNM y)=toNativeSite y:=by
    rw [←actualOldNativePhysicalParentToNative432, fineCenterParent]
  rw [←hc]
  exact actualOldNativeParentReachDist432 step.L hNM _ _ _
    ⟨canonicalRoute (Lift i),rawLiftLen T B hB i,rfl⟩

private theorem rawRouteFromSite(y:Site M.val)(x:Site N.val)(p0:List Step)(e:Link N.val)
    (C0:ℕ)(hx:dist (toNativeSite y) (p x)≤(C0:ℝ))
    (he:e∈actualRouteReads x p0):
    dist (toNativeSite y) (p e.1)≤(C0+p0.length:ℕ):=by
  have h:=actualOldNativeParentReachDist432 step.L hNM x e.1 _
    (actualOldNativeReadEndpointsReach432 x p0 e he).1
  exact (dist_triangle _ _ _).trans (by push_cast;linarith)

theorem actualRawSharedFrameParentRadiusJan02(y:Site M.val)(e:Link N.val)
    (he:e∈rawFrameCompleteReads432 G y):
    dist (toNativeSite y) (p e.1)≤(12*B+2:ℕ):=by
  classical
  simp only [rawFrameCompleteReads432,rawFrameTestReads432,rawFrameAxialReads432,
    rawFrameEligibilityReads432,Finset.mem_union] at he
  rcases he with ((hroot|hpair)|haxial)|(hedge|hface)
  · obtain ⟨i,_,h⟩:=Finset.mem_biUnion.mp hroot
    obtain ⟨o,_,h⟩:=Finset.mem_biUnion.mp h
    have h0:=rawRouteFromSite (step:=step) (hNM:=hNM) y _ _ e (4*B)
      (rawParentSite T axialDecode member decode δF δQ Cn B hB y P.r0)
      (List.mem_toFinset.mp h)
    have hl:=rawRootLen T B hB i o
    exact h0.trans (by exact_mod_cast (show 4*B+(G.rootPath y i o).length≤12*B+2 by
      change 4*B+(actualOrderedLiftRoute o (Lift i)).length≤_;omega))
  · obtain ⟨i,_,h⟩:=Finset.mem_biUnion.mp hpair
    obtain ⟨j,_,h⟩:=Finset.mem_biUnion.mp h
    obtain ⟨o,_,h⟩:=Finset.mem_biUnion.mp h
    have h0:=rawRouteFromSite (step:=step) (hNM:=hNM) y _ _ e (4*B)
      (rawParentSite T axialDecode member decode δF δQ Cn B hB y i)
      (List.mem_toFinset.mp h)
    have hl:=rawPairLen T B hB i j o
    exact h0.trans (by exact_mod_cast (show 4*B+(G.pairPath y i j o).length≤12*B+2 by
      change 4*B+(actualOrderedLiftRoute o (Lift j-Lift i)).length≤_;omega))
  · obtain ⟨a,_,h⟩:=Finset.mem_biUnion.mp haxial
    obtain ⟨i,_,h⟩:=Finset.mem_biUnion.mp h
    have h0:=rawRouteFromSite (step:=step) (hNM:=hNM) y _ _ e (4*B)
      (rawParentSite T axialDecode member decode δF δQ Cn B hB y (axialDecode y a).1)
      (List.mem_toFinset.mp h)
    have hl:=rawPairLen T B hB (axialDecode y a).1 i (axialDecode y a).2
    exact h0.trans (by exact_mod_cast (show 4*B+(G.axialPath y a i).length≤12*B+2 by
      change 4*B+(actualOrderedLiftRoute (axialDecode y a).2
        (Lift i-Lift (axialDecode y a).1)).length≤_;omega))
  · obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hedge
    rw [←ha]
    exact (rawParentSite T axialDecode member decode δF δQ Cn B hB y a.val.1).trans
      (by exact_mod_cast (show 4*B≤12*B+2 by omega))
  · obtain ⟨f,_,hf⟩:=Finset.mem_biUnion.mp hface
    have ht:=rawParentSite T axialDecode member decode δF δQ Cn B hB y f.val.1
    simp only [rawFacePhysicalReads432,Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with he|he|he|he
    · rw [he]
      exact ht.trans (by exact_mod_cast (show 4*B≤12*B+2 by omega))
    · rw [he]
      exact (dist_triangle (toNativeSite y) (p (G.site y f.val.1)) _).trans (by push_cast at ht ⊢
        linarith [actualOldNativeParentAdvanceDist432 step.L hNM
          (G.site y f.val.1) f.val.2.1])
    · rw [he]
      exact (dist_triangle (toNativeSite y) (p (G.site y f.val.1)) _).trans (by push_cast at ht ⊢
        linarith [actualOldNativeParentAdvanceDist432 step.L hNM
          (G.site y f.val.1) f.val.2.2])
    · rw [he]
      exact ht.trans (by exact_mod_cast (show 4*B≤12*B+2 by omega))

/-- Full raw bond read contains both complete endpoint frames
and every actual connector alternative. Choose the genuine
endpoint from which this read is reached; no independent
candidate sampling or path truncation. -/
theorem actualRawSharedBondParentRadiusJan02(bond:Link M.val)(e:Link N.val)
    (he:e∈rawBondCompleteReads432 G bond):
    ∃y:Site M.val,(y=bond.1∨y=advance bond.1 bond.2)∧
      dist (toNativeSite y) (p e.1)≤(12*B+step.L+2:ℕ):=by
  classical
  simp only [rawBondCompleteReads432,Finset.mem_union] at he
  rcases he with (hl|hr)|hc
  · exact ⟨bond.1,Or.inl rfl,
      (actualRawSharedFrameParentRadiusJan02 T axialDecode member decode δF δQ Cn B hB bond.1 e hl).trans
        (by exact_mod_cast (show 12*B+2≤12*B+step.L+2 by omega))⟩
  · exact ⟨advance bond.1 bond.2,Or.inr rfl,
      (actualRawSharedFrameParentRadiusJan02 T axialDecode member decode δF δQ Cn B hB _ e hr).trans
        (by exact_mod_cast (show 12*B+2≤12*B+step.L+2 by omega))⟩
  · obtain ⟨b,_,hb⟩:=Finset.mem_biUnion.mp hc
    have ht:=rawRouteFromSite (step:=step) (hNM:=hNM) bond.1 _ _ e (4*B)
      (rawParentSite T axialDecode member decode δF δQ Cn B hB bond.1 (member bond b))
      (List.mem_toFinset.mp hb)
    exact ⟨bond.1,Or.inl rfl,ht.trans (by
      rw [List.length_replicate]
      exact_mod_cast (show 4*B+step.L≤12*B+step.L+2 by omega))⟩

end
end Step17Source.Occupied.Marked
