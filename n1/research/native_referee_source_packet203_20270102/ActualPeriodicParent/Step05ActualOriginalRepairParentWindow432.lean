import Step05ActualOriginalRepairGenericCoverage432

/-! Exact dependence of retained original cut piece on the complete
set of neighboring parents, including all negative competing
candidate tests. This permits finite common-lift periodic patches
without assuming remote cells are irrelevant. -/
namespace XuGap.ActualRepairRectCuts432
noncomputable section

def actualMeetingParents432 (parents:Finset Rect)(P:Rect):Finset Rect:=by
  classical
  exact parents.filter (meets P)

theorem rectRelInteriorNonempty432 (P:Rect):∃x,relInterior P x:=by
  let x:Fin 4 → ℚ:=fun j=>((P.lo j:ℚ)+(P.hi j:ℚ))/2
  refine ⟨x,?_⟩
  intro j
  by_cases he:P.lo j=P.hi j
  · simp [x,he]
  · have hP:P.lo j<P.hi j:=lt_of_le_of_ne (P.ordered j) he
    have hQ:(P.lo j:ℚ)<(P.hi j:ℚ):=by exact_mod_cast hP
    rw [if_neg he]
    dsimp [x]
    exact ⟨by linarith,by linarith⟩

theorem actualCutEndpointsLocal432 (parents parents':Finset Rect)(P:Rect)
    (h:actualMeetingParents432 parents P=actualMeetingParents432 parents' P)
    (j:Fin 4):cutEndpoints parents P j=cutEndpoints parents' P j:=by
  classical
  change parents.filter (meets P)=parents'.filter (meets P) at h
  unfold cutEndpoints
  rw [h]

/-- Explicit endpoint characterization avoids changing dependent
CutPieceData types when the surrounding parent list is restricted. -/
theorem actualCutPieceEndpointCharacter432 (parents:Finset Rect)(P R:Rect):
    R∈cutPieces parents P↔
      subrect R P∧active R=active P∧
      ∀j,R.lo j∈cutEndpoints parents P j∧R.hi j∈cutEndpoints parents P j∧
        ∀c∈cutEndpoints parents P j,¬(R.lo j<c∧c<R.hi j):=by
  classical
  constructor
  · intro hR
    refine ⟨cutPiece_subrect parents P R hR,cutPiece_active parents P R hR,?_⟩
    obtain ⟨d,_,rfl⟩:=Finset.mem_image.mp hR
    exact fun j=>⟨(d.val.1 j).property,(d.val.2 j).property,
      (d.property j).2.2.2.2⟩
  · rintro ⟨hs,ha,hEnd⟩
    let d:CutChoice parents P×CutChoice parents P:=
      (fun j=>⟨R.lo j,(hEnd j).1⟩,fun j=>⟨R.hi j,(hEnd j).2.1⟩)
    have hv:validCutPair parents P d:=by
      intro j
      refine ⟨R.ordered j,?_,(hs j).1,(hs j).2,(hEnd j).2.2⟩
      intro hj
      have hm:j∈active P:=by simpa [active] using hj
      have hr:j∈active R:=by rwa [ha]
      have hr' : R.lo j<R.hi j := by simpa [active] using hr
      exact hr'
    let d':CutPieceData parents P:=⟨d,hv⟩
    have he:realizePiece parents P d'=R:=by
      apply subrect_antisymm
      all_goals intro j;exact ⟨le_rfl,le_rfl⟩
    exact Finset.mem_image.mpr ⟨d',Finset.mem_univ _,he⟩

theorem actualCutPiecesLocal432 (parents parents':Finset Rect)(P:Rect)
    (h:actualMeetingParents432 parents P=actualMeetingParents432 parents' P):
    cutPieces parents P=cutPieces parents' P:=by
  classical
  ext R
  rw [actualCutPieceEndpointCharacter432,actualCutPieceEndpointCharacter432]
  simp_rw [actualCutEndpointsLocal432 parents parents' P h]

/-- Original least-rank retention tests only meeting parent
candidates, proved by actual nonempty relative interior; this
is not an assumption that negative queries can be erased. -/
theorem actualRetainedPieceLocal432 (parents parents':Finset Rect)
    (rank:Rect → ℕ)(P R:Rect)
    (h:actualMeetingParents432 parents P=actualMeetingParents432 parents' P):
    retainedPiece parents rank P R↔retainedPiece parents' rank P R:=by
  classical
  have hmem:∀Q,meets P Q → (Q∈parents↔Q∈parents'):=by
    intro Q hM
    have he:=congrArg (fun S:Finset Rect=>Q∈S) h
    simpa [actualMeetingParents432,hM] using Iff.of_eq he
  have hself:meets P P:=fun j=>⟨P.ordered j,P.ordered j⟩
  have hCuts:=actualCutPiecesLocal432 parents parents' P h
  obtain ⟨x,hx⟩:=rectRelInteriorNonempty432 R
  have competitor:∀Q,R∈cutPieces parents P → 
      (∀y,relInterior R y → relInterior Q y) → meets P Q:=by
    intro Q hR hQ
    exact commonPoint_meets
      (contains_subrect (cutPiece_subrect parents P R hR) (relInterior_contains R x hx))
      (relInterior_contains Q x (hQ x hx))
  constructor
  · intro hR
    refine ⟨(hmem P hself).mp hR.1,by rw [←hCuts]; exact hR.2.1,?_⟩
    intro Q hQ hp hRel
    exact hR.2.2 Q ((hmem Q (competitor Q hR.2.1 hRel)).mpr hQ) hp hRel
  · intro hR
    have hOld:R∈cutPieces parents P:=by rw [hCuts]; exact hR.2.1
    refine ⟨(hmem P hself).mpr hR.1,hOld,?_⟩
    intro Q hQ hp hRel
    exact hR.2.2 Q ((hmem Q (competitor Q hOld hRel)).mp hQ) hp hRel

#print axioms actualCutPiecesLocal432
#print axioms actualRetainedPieceLocal432
end
end XuGap.ActualRepairRectCuts432
