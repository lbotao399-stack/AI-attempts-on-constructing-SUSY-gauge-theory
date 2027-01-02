import Step05ActualOriginalPeriodicPatchPass432

/-! Exact local chart matching for all descending passes.
Inductive input is equality of all actual parent rectangles
meeting the current window. Each pass loses at most 4H of halo;
actual facets are exact, so no additional loss. Native replay
pending. -/
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local instance (W : Rect) : DecidablePred (meets W) := Classical.decPred _
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

theorem actualWindowMonotone432 (x:Site n)(d D:ℕ)(h:d≤D):
    subrect (queryWindowRect432 x d) (queryWindowRect432 x D):=by
  intro j
  have hh:(d:ℤ)≤(D:ℤ):=by exact_mod_cast h
  constructor <;> change _≤_ <;> dsimp [queryWindowRect432] <;> omega

theorem actualWindowMeetsMonotone432 (x:Site n)(d D:ℕ)(h:d≤D)(P:Rect)
    (hP:meets (queryWindowRect432 x d) P):
    meets (queryWindowRect432 x D) P:=by
  intro j
  have hh:=actualWindowMonotone432 x d D h j
  exact ⟨hh.1.trans (hP j).1,(hP j).2.trans hh.2⟩

theorem actualPeriodicWindowRestrict432 {H:ℕ}
    (parents:Finset (PeriodicRect432 n H))(x:Site n)(d D:ℕ)(h:d≤D)
    (hN:D+4*H<n):
    (periodicWindowParents432 parents x D).filter (meets (queryWindowRect432 x d))=
      periodicWindowParents432 parents x d:=by
  classical
  ext R
  constructor
  · intro hr
    obtain ⟨P,hP,hL⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp hr).1
    obtain ⟨k,hR,_⟩:=periodicWindowLiftUnpack432 x D P R hL
    have hWin:meets (queryWindowRect432 x d) R:=(Finset.mem_filter.mp hr).2
    apply Finset.mem_biUnion.mpr
    refine ⟨P,hP,?_⟩
    rw [hR]
    exact periodicWindowLiftComplete432 x d (by omega) P k (by rwa [←hR])
  · intro hr
    obtain ⟨P,hP,hL⟩:=Finset.mem_biUnion.mp hr
    obtain ⟨k,hR,hWin⟩:=periodicWindowLiftUnpack432 x d P R hL
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨P,hP,?_⟩,hWin⟩
    rw [hR]
    exact periodicWindowLiftComplete432 x D hN P k
      (by rw [←hR];exact actualWindowMeetsMonotone432 x d D h R hWin)

theorem actualLocalParentMeetingMatch432 (x:Site n)(d D H:ℕ)(hd:d+4*H≤D)
    (A B:Finset Rect)(hAB:A.filter (meets (queryWindowRect432 x D))=
      B.filter (meets (queryWindowRect432 x D)))
    (P:Rect)(hw:∀j,P.hi j-P.lo j≤(4*H:ℤ))
    (hP:meets (queryWindowRect432 x d) P):
    actualMeetingParents432 A P=actualMeetingParents432 B P:=by
  classical
  ext Q
  have hh:∀(hM:meets P Q),
      Q∈A↔Q∈B:=by
    intro hM
    have hWin:=actualWindowNeighbor432 x d D H hd P Q hw hP hM
    have he:=congrArg (fun F:Finset Rect=>Q∈F) hAB
    simpa [hWin] using Iff.of_eq he
  by_cases hm:meets P Q
  · simpa [actualMeetingParents432,hm] using hh hm
  · simp [actualMeetingParents432,hm]

theorem actualLiftRetainWindowMatch432 (x:Site n)(d D H:ℕ)(hd:d+4*H≤D)
    (A B:Finset Rect)(rank:Rect → ℕ)
    (hAB:A.filter (meets (queryWindowRect432 x D))=
      B.filter (meets (queryWindowRect432 x D)))
    (hA:∀P∈A,∀j,P.hi j-P.lo j≤(4*H:ℤ))
    (hB:∀P∈B,∀j,P.hi j-P.lo j≤(4*H:ℤ)):
    (actualLiftRetainAll432 A rank).filter (meets (queryWindowRect432 x d))=
      (actualLiftRetainAll432 B rank).filter (meets (queryWindowRect432 x d)):=by
  classical
  ext R
  constructor
  · intro hR
    obtain ⟨P,hP,hRP⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp hR).1
    have hRet:retainedPiece A rank P R:=(Finset.mem_filter.mp hRP).2
    have hWin:meets (queryWindowRect432 x d) R:=(Finset.mem_filter.mp hR).2
    have hPWin:=meetsWindowOfSubrect432 _ R P (cutPiece_subrect A P R hRet.2.1) hWin
    have hM:=actualLocalParentMeetingMatch432 x d D H hd A B hAB P (hA P hP) hPWin
    have hRet' :=(actualRetainedPieceLocal432 A B rank P R hM).mp hRet
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨P,hRet'.1,Finset.mem_filter.mpr ⟨hRet'.2.1,hRet'⟩⟩,hWin⟩
  · intro hR
    obtain ⟨P,hP,hRP⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp hR).1
    have hRet:retainedPiece B rank P R:=(Finset.mem_filter.mp hRP).2
    have hWin:meets (queryWindowRect432 x d) R:=(Finset.mem_filter.mp hR).2
    have hPWin:=meetsWindowOfSubrect432 _ R P (cutPiece_subrect B P R hRet.2.1) hWin
    have hM:=actualLocalParentMeetingMatch432 x d D H hd A B hAB P (hB P hP) hPWin
    have hRet' :=(actualRetainedPieceLocal432 B A rank P R hM.symm).mp hRet
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨P,hRet'.1,Finset.mem_filter.mpr ⟨hRet'.2.1,hRet'⟩⟩,hWin⟩

theorem actualLiftFacetWindowMatch432 (x:Site n)(d:ℕ)(A B:Finset Rect)
    (hAB:A.filter (meets (queryWindowRect432 x d))=
      B.filter (meets (queryWindowRect432 x d))):
    (A.biUnion actualFacets432).filter (meets (queryWindowRect432 x d))=
      (B.biUnion actualFacets432).filter (meets (queryWindowRect432 x d)):=by
  classical
  ext R
  constructor
  · intro hR
    obtain ⟨P,hP,hRP⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp hR).1
    have hWin:meets (queryWindowRect432 x d) R:=(Finset.mem_filter.mp hR).2
    have hPWin:=meetsWindowOfSubrect432 _ R P (actualFacetInParent432 P R hRP) hWin
    have hP':P∈B:=(Finset.mem_filter.mp (hAB ▸ Finset.mem_filter.mpr ⟨hP,hPWin⟩)).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨P,hP',hRP⟩,hWin⟩
  · intro hR
    obtain ⟨P,hP,hRP⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp hR).1
    have hWin:meets (queryWindowRect432 x d) R:=(Finset.mem_filter.mp hR).2
    have hPWin:=meetsWindowOfSubrect432 _ R P (actualFacetInParent432 P R hRP) hWin
    have hP':P∈A:=(Finset.mem_filter.mp (hAB.symm ▸ Finset.mem_filter.mpr ⟨hP,hPWin⟩)).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨P,hP',hRP⟩,hWin⟩

theorem periodicFacetNormalizedUnpack432 {H:ℕ}
    (P Q:PeriodicRect432 n H)(hQ:Q∈periodicFacets432 P):
    ∃j b,j∈active (standardRectLift432 P)∧
      ∃hw:∀a,(freezeFacet432 (standardRectLift432 P) j b).hi a-
        (freezeFacet432 (standardRectLift432 P) j b).lo a≤(4*H:ℤ),
      normalizeRect432 H (freezeFacet432 (standardRectLift432 P) j b) hw=Q:=by
  classical
  unfold periodicFacets432 at hQ
  obtain ⟨⟨R,hRmem⟩,_,he⟩:=Finset.mem_image.mp hQ
  obtain ⟨⟨j,b⟩,hjb,hR⟩:=Finset.mem_image.mp hRmem
  change freezeFacet432 (standardRectLift432 P) j b = R at hR
  subst R
  exact ⟨j,b,(Finset.mem_product.mp hjb).1,_,he⟩

theorem actualPeriodicFacetMem432 {H:ℕ}
    (P:PeriodicRect432 n H)(j:Fin 4)(b:Bool)(hj:j∈active (standardRectLift432 P))
    (hw:∀a,(freezeFacet432 (standardRectLift432 P) j b).hi a-
      (freezeFacet432 (standardRectLift432 P) j b).lo a≤(4*H:ℤ)):
    normalizeRect432 H (freezeFacet432 (standardRectLift432 P) j b) hw∈periodicFacets432 P:=by
  classical
  unfold periodicFacets432
  have hm:freezeFacet432 (standardRectLift432 P) j b∈actualFacets432 (standardRectLift432 P):=
    Finset.mem_image.mpr ⟨(j,b),Finset.mem_product.mpr ⟨hj,Finset.mem_univ _⟩,rfl⟩
  exact Finset.mem_image.mpr ⟨⟨_,hm⟩,Finset.mem_attach _ _,rfl⟩

/-- Actual facet pass, no extra window loss. A queried facet is
contained in its parent, so local parent roster suffices exactly. -/
theorem actualPeriodicPatchFacets432 {H:ℕ}(parents:Finset (PeriodicRect432 n H))
    (x:Site n)(D:ℕ)(hN:D+4*H<n):
    ((periodicWindowParents432 parents x D).biUnion actualFacets432).filter
      (meets (queryWindowRect432 x D))=
        periodicWindowParents432 (parents.biUnion periodicFacets432) x D:=by
  classical
  ext R
  constructor
  · intro hR
    obtain ⟨P1,hP1,hRF⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp hR).1
    obtain ⟨P,hP,hP1'⟩:=Finset.mem_biUnion.mp hP1
    obtain ⟨k,hPk,_⟩:=periodicWindowLiftUnpack432 x D P P1 hP1'
    obtain ⟨⟨j,b⟩,hjb,he⟩:=Finset.mem_image.mp hRF
    let F:=freezeFacet432 (standardRectLift432 P) j b
    have hj:j∈active (standardRectLift432 P):=by
      have hh: j∈active P1:=(Finset.mem_product.mp hjb).1
      simpa [hPk,shiftRectActive432] using hh
    have hRlift:R=shiftRect432 F (periodShiftVector432 n k):=by
      rw [←he,hPk,actualFreezeFacetShift432]
    have hw:∀a,F.hi a-F.lo a≤(4*H:ℤ):=fun a=>
      (rectWidthSub432 (freezeFacet_subrect432 (standardRectLift432 P) j b) a).trans
        (standardWidthBound432 P a)
    let Q : PeriodicRect432 n H := normalizeRect432 (n:=n) H F hw
    have hQ:Q∈parents.biUnion periodicFacets432:=
      Finset.mem_biUnion.mpr ⟨P,hP,actualPeriodicFacetMem432 P j b hj hw⟩
    obtain ⟨s,hs⟩:=actualNormalizeRectLift432 (n:=n) H F hw
    have hRlift':R=shiftRect432 (standardRectLift432 Q) (periodShiftVector432 n (s+k)):=by
      rw [periodShiftAdd432,←shiftRectAdd432,hs,←hRlift]
    exact Finset.mem_biUnion.mpr ⟨Q,hQ,by
      rw [hRlift']
      exact periodicWindowLiftComplete432 x D hN Q (s+k)
        (by rw [←hRlift'];exact (Finset.mem_filter.mp hR).2)⟩
  · intro hR
    obtain ⟨Q,hQ,hRwin⟩:=Finset.mem_biUnion.mp hR
    obtain ⟨t,hRt,hWin⟩:=periodicWindowLiftUnpack432 x D Q R hRwin
    obtain ⟨P,hP,hPQ⟩:=Finset.mem_biUnion.mp hQ
    obtain ⟨j,b,hj,hw,hF⟩:=periodicFacetNormalizedUnpack432 P Q hPQ
    let F:=freezeFacet432 (standardRectLift432 P) j b
    obtain ⟨s,hs⟩:=actualNormalizeRectLift432 (n:=n) H F hw
    rw [hF] at hs
    let k:=t-s
    let P1:=shiftRect432 (standardRectLift432 P) (periodShiftVector432 n k)
    have hRl:shiftRect432 F (periodShiftVector432 n k)=R:=by
      rw [←hs,shiftRectAdd432,←periodShiftAdd432]
      have he:s+k=t:=by dsimp [k];abel
      rw [he,←hRt]
    have hRF:freezeFacet432 P1 j b=R:=by
      rw [actualFreezeFacetShift432]
      exact hRl
    have hRP:subrect R P1:=by rw [←hRF];exact freezeFacet_subrect432 _ _ _
    have hPWin:=meetsWindowOfSubrect432 _ R P1 hRP hWin
    have hP1:P1∈periodicWindowParents432 parents x D:=
      Finset.mem_biUnion.mpr ⟨P,hP,periodicWindowLiftComplete432 x D hN P k hPWin⟩
    have hRin:R∈actualFacets432 P1:=Finset.mem_image.mpr
      ⟨(j,b),Finset.mem_product.mpr ⟨by simpa [P1,shiftRectActive432] using hj,Finset.mem_univ _⟩,hRF⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨P1,hP1,hRin⟩,hWin⟩

theorem actualLiftRetainedWidth432 (parents:Finset Rect)(rank:Rect → ℕ)(H:ℕ)
    (hw:∀P∈parents,∀j,P.hi j-P.lo j≤(4*H:ℤ)):
    ∀R∈actualLiftRetainAll432 parents rank,∀j,R.hi j-R.lo j≤(4*H:ℤ):=by
  classical
  intro R hR j
  obtain ⟨P,hP,hRP⟩:=Finset.mem_biUnion.mp hR
  exact (rectWidthSub432 (cutPiece_subrect _ _ _ (Finset.mem_filter.mp hRP).1) j).trans (hw P hP j)

theorem actualLiftFacetWidth432 (parents:Finset Rect)(H:ℕ)
    (hw:∀P∈parents,∀j,P.hi j-P.lo j≤(4*H:ℤ)):
    ∀R∈parents.biUnion actualFacets432,∀j,R.hi j-R.lo j≤(4*H:ℤ):=by
  classical
  intro R hR j
  obtain ⟨P,hP,hRP⟩:=Finset.mem_biUnion.mp hR
  exact (rectWidthSub432 (actualFacetInParent432 P R hRP) j).trans (hw P hP j)

theorem periodicWindowWidth432 {H:ℕ}(parents:Finset (PeriodicRect432 n H))
    (x:Site n)(D:ℕ):
    ∀R∈periodicWindowParents432 parents x D,∀j,R.hi j-R.lo j≤(4*H:ℤ):=by
  classical
  intro R hR j
  obtain ⟨P,_,hRP⟩:=Finset.mem_biUnion.mp hR
  obtain ⟨k,rfl,_⟩:=periodicWindowLiftUnpack432 x D P R hRP
  have hh:=standardWidthBound432 P j
  change (standardRectLift432 P).hi j+periodShiftVector432 n k j-
    ((standardRectLift432 P).lo j+periodShiftVector432 n k j)≤(4*H:ℤ)
  omega

/-- ALL finite descending passes match in retained local window.
Remaining global stratification binding uses this theorem with
k=5,D=40H,d=20H, not a generic assumed cell model. -/
theorem actualPeriodicPatchAllDescents432 {H:ℕ}(r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup):
    ∀k (parents:Finset (PeriodicRect432 n H))(A:Finset Rect)(x:Site n)(d D:ℕ),
      d+4*H*k≤D → D+4*H<n → 8*H<n → 
      A.filter (meets (queryWindowRect432 x D))=periodicWindowParents432 parents x D → 
      (∀P∈A,∀j,P.hi j-P.lo j≤(4*H:ℤ)) → 
      (actualLiftDescend432 (rectOriginalRank432 r a) k A).filter (meets (queryWindowRect432 x d))=
        periodicWindowParents432 (actualDescendingCells432 r a k parents) x d:=by
  classical
  intro k
  induction k with
  | zero =>simp [actualLiftDescend432,actualDescendingCells432,periodicWindowParents432]
  | succ k ih =>
    intro parents A x d D hD hN hlarge hA hw
    let d1:=d+4*H*k
    let B:=periodicWindowParents432 parents x D
    let AR:=actualLiftRetainAll432 A (rectOriginalRank432 r a)
    let PR:=periodicRetainAll432 r a parents
    have hd:d1+4*H≤D:=by
      dsimp [d1]
      rw [Nat.mul_succ] at hD
      omega
    have hB:B.filter (meets (queryWindowRect432 x D))=B:=
      actualPeriodicWindowRestrict432 parents x D D le_rfl hN
    have hAB:A.filter (meets (queryWindowRect432 x D))=
        B.filter (meets (queryWindowRect432 x D)):=hA.trans hB.symm
    have hR:AR.filter (meets (queryWindowRect432 x d1))=
      periodicWindowParents432 PR x d1:=
      (actualLiftRetainWindowMatch432 x d1 D H hd A B (rectOriginalRank432 r a)
        hAB hw (periodicWindowWidth432 parents x D)).trans
      (actualPeriodicPatchRetainPass432 r a parents x d1 D hd hN hlarge)
    let AF:=AR.biUnion actualFacets432
    let PF:=PR.biUnion periodicFacets432
    have hdN:d1+4*H<n:=hd.trans_lt (by omega)
    have hF:AF.filter (meets (queryWindowRect432 x d1))=
      periodicWindowParents432 PF x d1:=
      (actualLiftFacetWindowMatch432 x d1 AR (periodicWindowParents432 PR x d1)
        (hR.trans (actualPeriodicWindowRestrict432 PR x d1 d1 le_rfl hdN).symm)).trans
      (actualPeriodicPatchFacets432 PR x d1 hdN)
    have hwF:=actualLiftFacetWidth432 AR H (actualLiftRetainedWidth432 A _ H hw)
    have hTail:=ih PF AF x d d1 le_rfl hdN hlarge hF hwF
    have hd0:d+4*H≤D:=by dsimp [d1] at hd;omega
    have hR0:AR.filter (meets (queryWindowRect432 x d))=
      periodicWindowParents432 PR x d:=
      (actualLiftRetainWindowMatch432 x d D H hd0 A B (rectOriginalRank432 r a)
        hAB hw (periodicWindowWidth432 parents x D)).trans
      (actualPeriodicPatchRetainPass432 r a parents x d D hd0 hN hlarge)
    -- Filter distributes over union; periodic window parent extraction
    -- also distributes over union of exact IDs.
    simp only [actualLiftDescend432,actualDescendingCells432,Finset.filter_union]
    change AR.filter _ ∪ (actualLiftDescend432 _ k AF).filter _=
      periodicWindowParents432 (PR∪actualDescendingCells432 r a k PF) x d
    rw [hR0,hTail]
    simp [periodicWindowParents432,Finset.union_biUnion]

#print axioms actualPeriodicPatchFacets432
#print axioms actualPeriodicPatchAllDescents432
end
end XuGap.ActualRepairRectCuts432
