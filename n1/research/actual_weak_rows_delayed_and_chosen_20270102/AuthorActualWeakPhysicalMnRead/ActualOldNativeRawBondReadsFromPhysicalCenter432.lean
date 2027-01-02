import ActualOldNativeMismatchFaceBall432
import ActualOldNativeRawGoodBondReadRoster432
import ActualOldNativeRawWeakSiteParent432
noncomputable section
set_option quotPrecheck false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "RawSite" => XuGap.ActualFiniteSU2OverlapU01.Site
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:RawSite M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(hδQ:δQ≤1)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
local notation "FW(" q "," D ")" =>actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q) D
theorem actualOldNativeRawBondReadsFromPhysicalCenter432
    (q:RawSite M.val)(e0:Link M.val)(R D K:ℕ)(hn:nativeSupDist (toNativeSite q) (toNativeSite e0.1)≤R)
    (hD:R+2*(K/step.L)+3≤D)(hL:step.L≤K)
    (hLift:∀i:I,(canonicalRoute (T.lift i)).length≤K)
    (hPair:∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤K)
    (hRoot:∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤K)
    (f:Link N.val)(hf:f∈actualOldNativeRawGoodBondReads432 G e0):f∈FW(q,D):=by
  have hNear:∀y∈({e0.1,advance e0.1 e0.2}:Finset (RawSite M.val)),
      nativeSupDist (toNativeSite q) (toNativeSite y)≤R+1:=by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · omega
    · have ha:nativeSupDist (toNativeSite e0.1) (toNativeSite (advance e0.1 e0.2))≤1:=by
        simpa [endSigned,stepEnd] using actualOldNativeWeakEndpointRadius432 e0.1 [.inl e0.2]
      exact (actualOldNativeWeakSupTriangle432 _ _ _).trans (add_le_add hn ha)
  have hSite:∀y∈({e0.1,advance e0.1 e0.2}:Finset (RawSite M.val)),∀i:I,
      nativeSupDist (toNativeSite q) (nativeCenteredParent (m:=M.val) step.L ((G).site y i))
        ≤R+K/step.L+2:=by
    intro y hy i
    have h1:=hNear y hy
    have h2:nativeSupDist (toNativeSite y) (nativeCenteredParent (m:=M.val) step.L ((G).site y i))≤K/step.L+1:=
      actualOldNativeRawSiteParentRadius432 step hNM y (T.lift i) K (hLift i)
    exact (actualOldNativeWeakSupTriangle432 (toNativeSite q) (toNativeSite y) (nativeCenteredParent (m:=M.val) step.L ((G).site y i))).trans (by omega)
  have hP:∀y∈({e0.1,advance e0.1 e0.2}:Finset (RawSite M.val)),∀i j o,∀f∈actualRouteReads
      ((G).site y i) ((G).pairPath y i j o),f∈FW(q,D):=by
    intro y hy i j o f he
    exact actualOldNativeWeakFinePathInside432 step hNM (toNativeSite q) D (R+K/step.L+2) K
      ((G).site y i) ((G).pairPath y i j o) (hSite y hy i) (hPair i j o) (by omega) f he
  have hR:∀y∈({e0.1,advance e0.1 e0.2}:Finset (RawSite M.val)),∀i o,∀f∈actualRouteReads
      ((G).site y ((G).root y)) ((G).rootPath y i o),f∈FW(q,D):=by
    intro y hy i o f he
    exact actualOldNativeWeakFinePathInside432 step hNM (toNativeSite q) D (R+K/step.L+2) K
      ((G).site y ((G).root y)) ((G).rootPath y i o) (hSite y hy ((G).root y)) (hRoot i o) (by omega) f he
  have hS:∀j:TagB,∀f∈actualRouteReads ((G).site e0.1 ((G).sampleLeft e0 j))
      (List.replicate step.L (.inl e0.2)),f∈FW(q,D):=by
    intro j f he
    exact actualOldNativeWeakFinePathInside432 step hNM (toNativeSite q) D (R+K/step.L+2) K
      ((G).site e0.1 ((G).sampleLeft e0 j)) (List.replicate step.L (.inl e0.2))
      (hSite e0.1 (by simp) _) (by simpa using hL) (by omega) f he
  have hsite (y:RawSite M.val)(hy:y∈({e0.1,advance e0.1 e0.2}:Finset (RawSite M.val)))
      (hh:f∈actualOldNativeRawGoodSiteReads432 G y):f∈FW(q,D):=by
    unfold actualOldNativeRawGoodSiteReads432 at hh
    rcases Finset.mem_union.mp hh with hp|hr
    · obtain ⟨a,_,ha⟩:=Finset.mem_biUnion.mp hp
      exact hP y hy a.1 a.2.1 a.2.2 f (List.mem_toFinset.mp ha)
    · obtain ⟨a,_,ha⟩:=Finset.mem_biUnion.mp hr
      exact hR y hy a.1 a.2 f (List.mem_toFinset.mp ha)
  unfold actualOldNativeRawGoodBondReads432 at hf
  rcases Finset.mem_union.mp hf with hsites|hline
  · rcases Finset.mem_union.mp hsites with h0|h1
    · exact hsite _ (by simp) h0
    · exact hsite _ (by simp) h1
  · obtain ⟨j,_,hj⟩:=Finset.mem_biUnion.mp hline
    exact hS j f (List.mem_toFinset.mp hj)
end Step17Source.Occupied.Marked
end
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawBondReadsFromPhysicalCenter432
