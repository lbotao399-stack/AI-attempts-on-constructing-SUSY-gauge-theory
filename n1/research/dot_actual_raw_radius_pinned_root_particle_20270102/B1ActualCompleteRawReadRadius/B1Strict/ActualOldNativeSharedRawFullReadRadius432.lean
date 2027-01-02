import ActualOldNativeRawFullReadRoster432
import ActualOldNativeRawSharedSiteGeometry432
import ActualOldNativeAnyNoiseBondSharpParentBall432
/-! Literal shared raw geometry: all-branch guard and fallback support lies
in the same sharp coarse-parent ball. Includes actual eligibility edge
and sorted plaquette stored factors, without assuming successful tests. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualReplicaParent851
  XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section
set_option maxHeartbeats 3000000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
  (member:Link M.val→TagB→I)
  (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
  (δF δQ Cn:ℝ)
local notation "G" => (actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn)

theorem actualOldNativeSharedRawFullReadRadius432 (e:Link M.val)
    (P:ℕ)(hLift:∀i k,|T.lift i k|≤(P:ℤ)):
    let K:=step.L+8*P
    let w:=actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite e.1) (2*(K/step.L)+3)
    (∀y,(y=e.1∨y=advance e.1 e.2)→actualOldNativeRawFullSiteReads432 G y⊆w)∧
      actualOldNativeRawFullBondReads432 G e⊆w:=by
  dsimp only
  let K:=step.L+8*P
  let q:=toNativeSite e.1
  let R:=2*(K/step.L)+3
  let w:=actualOldFineParentWeakSet432 (N:=N) step.L q R
  have hSharp:=actualOldNativeAnyNoiseBondSharpParentBall432 (hNM:=hNM) T e P hLift member
  dsimp only at hSharp
  have hL:=step.hL
  have hcap:=actualOldNativeSharedLiftWeakPathCap432 T P hLift
  have hcan:∀i,(canonicalRoute (T.lift i)).length≤K:=by
    intro i
    rw [←actualOldOrderedLiftRouteLenEq432 (Equiv.refl _) _]
    exact hcap.2.2 i _
  have hnear:∀y,(y=e.1∨y=advance e.1 e.2)→nativeSupDist q (toNativeSite y)≤1:=by
    intro y hy
    rcases hy with rfl|rfl
    · simpa only [q,endSigned,List.length_nil] using (actualOldNativeWeakEndpointRadius432 e.1 ([]:List Step)).trans (by decide : (0:ℕ)≤1)
    · simpa [q,endSigned,stepEnd] using actualOldNativeWeakEndpointRadius432 e.1 [.inl e.2]
  have hstart:∀y,(y=e.1∨y=advance e.1 e.2)→∀i:I,
      nativeSupDist q (nativeCenteredParent (m:=M.val) step.L ((G).site y i))≤K/step.L+2:=by
    intro y hy i
    have h1:=hnear y hy
    have h2:=actualOldNativeRawSiteParentRadius432 step hNM y (T.lift i) K (hcan i)
    exact (actualOldNativeWeakSupTriangle432 q (toNativeSite y) (nativeCenteredParent (m:=M.val) step.L
      (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (T.lift i))))).trans (by omega)
  have hsmall:∀y,(y=e.1∨y=advance e.1 e.2)→∀i:I,∀p:List Step,
      p.length≤K→∀f∈actualRouteReads ((G).site y i) p,f∈w:=by
    intro y hy i p hp f hf
    exact actualOldNativeWeakFinePathInside432 step hNM q R (K/step.L+2) K _ _
      (hstart y hy i) hp (by unfold R;omega) f hf
  have hsite:∀y,(y=e.1∨y=advance e.1 e.2)→actualOldNativeRawFullSiteReads432 G y⊆w:=by
    intro y hy f hf
    simp only [actualOldNativeRawFullSiteReads432,Finset.mem_union] at hf
    rcases hf with (hf|hf)|(hf|(hf|hf))
    · obtain ⟨p,_,hp⟩:=Finset.mem_biUnion.mp hf
      exact hSharp.1 y hy p.1 p.2.1 p.2.2 f (List.mem_toFinset.mp hp)
    · obtain ⟨p,_,hp⟩:=Finset.mem_biUnion.mp hf
      -- actual root label has lift 0; literal (G).root path starts at fineCenter.
      have hroot: (G).site y ((G).root y)=fineCenter step.L step.hL hNM y:=by
        change endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (T.lift T.r0))=_
        rw [T.rootLift]
        simp [canonicalRoute,axisRoute,endSigned]
      change f∈(actualRouteReads ((G).site y ((G).root y)) ((G).rootPath y p.1 p.2)).toFinset at hp
      rw [hroot] at hp
      exact hSharp.2.1 y hy p.1 p.2 f (List.mem_toFinset.mp hp)
    · obtain ⟨p,_,hp⟩:=Finset.mem_biUnion.mp hf
      exact hSharp.1 y hy (axialDecode y p.1).1 p.2 (axialDecode y p.1).2 f (List.mem_toFinset.mp hp)
    · obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hf
      apply hsmall y hy a.val.1 [.inl a.val.2.2] (by change 1≤K;unfold K;omega)
      change ((G).site y a.val.1,a.val.2.2)∈actualRouteReads ((G).site y a.val.1) [.inl a.val.2.2]
      simp [actualRouteReads,stepStoredLink]
    · obtain ⟨a,_,ha⟩:=Finset.mem_biUnion.mp hf
      let x:=(G).site y a.val.1
      let μ:=a.val.2.1
      let ν:=a.val.2.2
      change f∈actualOldNativeRawFaceStoredReads432 x μ ν at ha
      have hh:f∈actualRouteReads x [.inl μ,.inl ν]∨f∈actualRouteReads x [.inl ν,.inl μ]:=by
        simpa [actualOldNativeRawFaceStoredReads432,actualRouteReads,stepStoredLink,stepEnd,or_assoc,or_left_comm,or_comm] using ha
      have hK:2≤K:=by
        -- If K=1, true positive face implies a nonzero lift, hence P>0.
        by_contra hn
        have hP:P=0:=by unfold K at hn;have:=step.hL;omega
        have hzero:∀i,T.lift i=0:=by
          intro i;funext k
          have h:=hLift i k
          rw [hP] at h
          change |T.lift i k|≤(0:ℤ) at h
          exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
        obtain ⟨j,hj⟩:=a.property.2.1
        have hj' := congrFun hj μ
        simp [μ,hzero,actualOldRawPatchUnit432] at hj'
      rcases hh with hh|hh
      · exact hsmall y hy a.val.1 [.inl μ,.inl ν] (by simpa using hK) f hh
      · exact hsmall y hy a.val.1 [.inl ν,.inl μ] (by simpa using hK) f hh
  refine ⟨hsite,?_⟩
  intro f hf
  simp only [actualOldNativeRawFullBondReads432,Finset.mem_union] at hf
  rcases hf with (hf|hf)|hf
  · exact hsite e.1 (Or.inl rfl) hf
  · exact hsite (advance e.1 e.2) (Or.inr rfl) hf
  · obtain ⟨j,_,hj⟩:=Finset.mem_biUnion.mp hf
    exact hSharp.2.2 j f (List.mem_toFinset.mp hj)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSharedRawFullReadRadius432
