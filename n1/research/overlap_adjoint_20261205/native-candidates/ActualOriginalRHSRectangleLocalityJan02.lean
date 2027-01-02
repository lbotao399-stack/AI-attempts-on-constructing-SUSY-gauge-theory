import B7ActualOldRHSXiPhysicalCellDecoder432
import ActualOriginalRHSCenterLocalityJan02

/-! Exact localized source of the actual rectangular subdivision.
The complete local competitor sets (including unsuccessful cuts
and lower-rank competitors) determine each actual next roster.
The geometric radius bounds are proved in the companion note;
these explicit native source lemmas await strict replay. -/
namespace Step17Source.Occupied.OriginalRHSRectangleLocalityJan02
open Step17Source.Occupied.Marked XuGap.ActualNativeFaceSelectorBall851
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : NeZero (2*n):=⟨by have hn:=NeZero.ne n;omega⟩
local notation "Rect"=>ActualOldRHSRectangle432 n
variable (H:ℕ)(χ χ':Site n→ℕ)(rank:Finset ℕ→ℕ)

/-- Every stored site in a bounded integer-sided rectangle is
within its maximum width of every other stored site in it,
even across the periodic seam. -/
theorem rectSiteDiameter (P:Rect)(W:ℕ)(hW:∀i,P.width i≤W)
    (x y:Site n)(hx:x∈actualOldRHSRectSites432 P)(hy:y∈actualOldRHSRectSites432 P):
    nativeSupDist x y≤W := by
  classical
  have hx':∀i,(x i-P.lo i).val≤P.width i:=(Finset.mem_filter.mp hx).2
  have hy':∀i,(y i-P.lo i).val≤P.width i:=(Finset.mem_filter.mp hy).2
  unfold nativeSupDist
  apply Nat.find_min' (existsRadius x y)
  let r:Index:=fun i=>((y i-P.lo i).val:ℤ)-((x i-P.lo i).val:ℤ)
  refine ⟨r,?_,?_⟩
  · funext i
    simp [torusShift,r,Int.cast_sub]
  · intro i
    unfold r
    have hxw:((x i-P.lo i).val:ℤ)≤W:=by exact_mod_cast (hx' i).trans (hW i)
    have hyw:((y i-P.lo i).val:ℤ)≤W:=by exact_mod_cast (hy' i).trans (hW i)
    rw [abs_le]
    omega

theorem rectParentRankLocal (P:Rect)
    (h:∀x∈actualOldRHSRectSites432 P,χ x=χ' x):
    actualOldRHSParentRank432 χ rank P=actualOldRHSParentRank432 χ' rank P := by
  classical
  unfold actualOldRHSParentRank432
  congr 1
  ext c
  constructor
  · intro hc
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hc
    exact Finset.mem_image.mpr ⟨x,hx,(h x hx).symm⟩
  · intro hc
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hc
    exact Finset.mem_image.mpr ⟨x,hx,h x hx⟩

/-- Exact original endpoint cuts are literally determined by
all intersecting parents, including every negative competitor
membership (not just retained parents). -/
theorem rectCutsLocal (parents parents':Finset Rect)(P:Rect)(i:Fin 4)
    (h:parents.filter (actualOldRHSRectIntersects432 P)=
      parents'.filter (actualOldRHSRectIntersects432 P)):
    actualOldRHSRectCuts432 parents P i=actualOldRHSRectCuts432 parents' P i := by
  unfold actualOldRHSRectCuts432
  rw [h]

theorem candidatePiecesLocal (parents parents':Finset Rect)(P:Rect)
    (h:parents.filter (actualOldRHSRectIntersects432 P)=
      parents'.filter (actualOldRHSRectIntersects432 P)):
    actualOldRHSCandidatePieces432 H parents P=actualOldRHSCandidatePieces432 H parents' P := by
  classical
  have hv:∀a b:Fin 4→Fin (4*H+1),
      actualOldRHSRectPieceValid432 H parents P a b↔
      actualOldRHSRectPieceValid432 H parents' P a b:=by
    intro a b
    unfold actualOldRHSRectPieceValid432
    simp_rw [rectCutsLocal parents parents' P _ h]
  unfold actualOldRHSCandidatePieces432
  congr 1
  ext ab
  simp [hv]

/-- This is the actual exact set of competing retained parent rank
tests at the true doubled midpoint of the candidate piece. -/
def localRankCompetitors (parents:Finset Rect)(P B:Rect):Finset Rect:=
  parents.filter (fun Q=>actualOldRHSRectCoplanar432 P Q∧
    actualOldRHSRectRelativeInside432 Q (actualOldRHSRectMidpoint432 B))

theorem actualRetainLocal (parents parents':Finset Rect)(P B:Rect)
    (h:localRankCompetitors parents P B=localRankCompetitors parents' P B)
    (hP:actualOldRHSParentRank432 χ rank P=actualOldRHSParentRank432 χ' rank P)
    (hQ:∀Q∈localRankCompetitors parents P B,
      actualOldRHSParentRank432 χ rank Q=actualOldRHSParentRank432 χ' rank Q):
    actualOldRHSRetainPiece432 χ rank parents P B↔
      actualOldRHSRetainPiece432 χ' rank parents' P B := by
  classical
  constructor
  · intro hp Q hq hcop hmid
    have hqq:Q∈localRankCompetitors parents P B:=by
      rw [h]
      exact Finset.mem_filter.mpr ⟨hq,hcop,hmid⟩
    have ho:=Finset.mem_filter.mp hqq
    rw [←hP,←hQ Q hqq]
    exact hp Q ho.1 ho.2.1 ho.2.2
  · intro hp Q hq hcop hmid
    have hqq:Q∈localRankCompetitors parents P B:=Finset.mem_filter.mpr ⟨hq,hcop,hmid⟩
    have ho:=Finset.mem_filter.mp (h ▸ hqq)
    rw [hP,hQ Q hqq]
    exact hp Q ho.1 ho.2.1 ho.2.2

/-- A retained piece in the actual source is selected by its true
parent and every original rank competitor. Exact local parent
intersection roster and rank-query equality suffice. -/
theorem retainedAtLocal (parents parents':Finset Rect)(B:Rect)
    (hPa:∀P,B∈actualOldRHSCandidatePieces432 H parents P→P∈parents→P∈parents')
    (hPb:∀P,B∈actualOldRHSCandidatePieces432 H parents' P→P∈parents'→P∈parents)
    (hCutA:∀P,B∈actualOldRHSCandidatePieces432 H parents P→P∈parents→
      parents.filter (actualOldRHSRectIntersects432 P)=parents'.filter (actualOldRHSRectIntersects432 P))
    (hCutB:∀P,B∈actualOldRHSCandidatePieces432 H parents' P→P∈parents'→
      parents.filter (actualOldRHSRectIntersects432 P)=parents'.filter (actualOldRHSRectIntersects432 P))
    (hRet:∀P,P∈parents→P∈parents'→B∈actualOldRHSCandidatePieces432 H parents P→
      (actualOldRHSRetainPiece432 χ rank parents P B↔
        actualOldRHSRetainPiece432 χ' rank parents' P B)):
    B∈actualOldRHSRetainedPieces432 H χ rank parents↔
      B∈actualOldRHSRetainedPieces432 H χ' rank parents' := by
  classical
  unfold actualOldRHSRetainedPieces432
  constructor
  · intro h
    obtain ⟨P,hp,hh⟩:=Finset.mem_biUnion.mp h
    obtain ⟨hB,hgood⟩:=Finset.mem_filter.mp hh
    have hp':=hPa P hB hp
    exact Finset.mem_biUnion.mpr ⟨P,hp',Finset.mem_filter.mpr
      ⟨candidatePiecesLocal H parents parents' P (hCutA P hB hp) ▸ hB,
        (hRet P hp hp' hB).mp hgood⟩⟩
  · intro h
    obtain ⟨P,hp',hh⟩:=Finset.mem_biUnion.mp h
    obtain ⟨hB',hgood⟩:=Finset.mem_filter.mp hh
    have hp:=hPb P hB' hp'
    have hB:= (candidatePiecesLocal H parents parents' P (hCutB P hB' hp')).symm ▸ hB'
    exact Finset.mem_biUnion.mpr ⟨P,hp,Finset.mem_filter.mpr
      ⟨hB,(hRet P hp hp' hB).mpr hgood⟩⟩

end
end Step17Source.Occupied.OriginalRHSRectangleLocalityJan02
