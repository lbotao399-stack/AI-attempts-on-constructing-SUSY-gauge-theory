import OriginalActualNativeFaceSelectorBall851
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-! Literal original §118.1 integer endpoint rectangle cuts in a
common periodic lift. Exact finite endpoint roster (all MEETING
parents, INCLUDING degenerate coordinates), no-cut intervals and
incident containment. This is the geometric core of descending
facets/CellComplex; periodic finite parent extraction and full
stratification code remain separate. No arbitrary rectangular grid. -/
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851
noncomputable section

structure Rect where
  lo hi:Index
  ordered:∀j,lo j≤hi j

instance : DecidableEq Rect:=Classical.decEq _

def contains (R:Rect)(x:Fin 4→ℚ):Prop:=
  ∀j,(R.lo j:ℚ)≤x j ∧ x j≤(R.hi j:ℚ)

def relInterior (R:Rect)(x:Fin 4→ℚ):Prop:=
  ∀j,if R.lo j=R.hi j then x j=(R.lo j:ℚ)
    else (R.lo j:ℚ)<x j ∧ x j<(R.hi j:ℚ)

def subrect (R P:Rect):Prop:=
  ∀j,P.lo j≤R.lo j ∧ R.hi j≤P.hi j

def meets (P Q:Rect):Prop:=
  ∀j,P.lo j≤Q.hi j ∧ Q.lo j≤P.hi j

def active (R:Rect):Finset (Fin 4):=
  Finset.univ.filter (fun j=>R.lo j<R.hi j)

def dim (R:Rect):ℕ:=(active R).card

def noInteriorCut (R Q:Rect):Prop:=
  ∀j,¬(R.lo j<Q.lo j ∧ Q.lo j<R.hi j) ∧
        ¬(R.lo j<Q.hi j ∧ Q.hi j<R.hi j)

theorem relInterior_contains (R:Rect)(x:Fin 4→ℚ)
    (hx:relInterior R x):contains R x:=by
  intro j
  have h:=hx j
  by_cases he:R.lo j=R.hi j
  · rw [if_pos he] at h
    rw [h,he]
    exact ⟨le_rfl,le_rfl⟩
  · rw [if_neg he] at h
    exact ⟨h.1.le,h.2.le⟩

theorem contains_subrect {R P:Rect}{x:Fin 4→ℚ}
    (h:subrect R P)(hx:contains R x):contains P x:=by
  intro j
  exact ⟨(by exact_mod_cast (h j).1).trans (hx j).1,
    (hx j).2.trans (by exact_mod_cast (h j).2)⟩

theorem commonPoint_meets {P Q:Rect}{x:Fin 4→ℚ}
    (hp:contains P x)(hq:contains Q x):meets P Q:=by
  intro j
  exact ⟨by exact_mod_cast (hp j).1.trans (hq j).2,
    by exact_mod_cast (hq j).1.trans (hp j).2⟩

/-- Core exact source condition: when every incident parent endpoint
is a cut, any retained piece whose relative interior hits that
parent's CLOSURE is entirely contained in it. Degenerate fixed
coordinates are part of the same proof. -/
theorem incidentContainment (R Q:Rect)(x:Fin 4→ℚ)
    (hcut:noInteriorCut R Q)(hx:relInterior R x)(hq:contains Q x):
    subrect R Q:=by
  intro j
  have hxj:=hx j
  have hqj:=hq j
  have hcuts:=hcut j
  by_cases he:R.lo j=R.hi j
  · rw [if_pos he] at hxj
    rw [hxj] at hqj
    exact ⟨by exact_mod_cast hqj.1,by rw [←he];exact_mod_cast hqj.2⟩
  · rw [if_neg he] at hxj
    constructor
    · by_contra! h
      have hh:Q.lo j<R.hi j:=by exact_mod_cast hqj.1.trans_lt hxj.2
      exact hcuts.1 ⟨h,hh⟩
    · by_contra! h
      have hh:R.lo j<Q.hi j:=by exact_mod_cast hxj.1.trans_le hqj.2
      exact hcuts.2 ⟨hh,h⟩

theorem subrect_active {R Q:Rect}(h:subrect R Q):active R⊆active Q:=by
  intro j hj
  simp only [active,Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
  exact (h j).1.trans_lt (hj.trans_le (h j).2)

theorem sameDim_subrect_active {R Q:Rect}(h:subrect R Q)(hd:dim R=dim Q):
    active R=active Q:=
  Finset.eq_of_subset_of_card_le (subrect_active h) (by simpa [dim] using hd.ge)

/-- If same-dimensional contained piece meets its parent in the
relative interior, its whole relative interior lies in the parent
relative interior. Inactive coordinates equal the same fixed plane. -/
theorem sameDim_subrect_relInterior {R Q:Rect}(h:subrect R Q)
    (hd:dim R=dim Q){x:Fin 4→ℚ}(hx:relInterior R x):relInterior Q x:=by
  intro j
  have ha:=sameDim_subrect_active h hd
  have hRq: R.lo j<R.hi j ↔ Q.lo j<Q.hi j:=by
    have hh:=congrArg (fun s:Finset (Fin 4)=>j∈s) ha
    simpa [active] using Iff.of_eq hh
  have hxj:=hx j
  by_cases hEq:Q.lo j=Q.hi j
  · rw [if_pos hEq]
    have hlo:= (h j).1
    have hhi:= (h j).2
    have hro:=R.ordered j
    have hR:R.lo j=R.hi j:=by omega
    have hfixed:R.lo j=Q.lo j:=by omega
    rw [if_pos hR] at hxj
    rw [hxj,hfixed]
  · rw [if_neg hEq]
    have hpos:Q.lo j<Q.hi j:=lt_of_le_of_ne (Q.ordered j) hEq
    have hR:¬R.lo j=R.hi j:=ne_of_lt (hRq.mpr hpos)
    rw [if_neg hR] at hxj
    exact ⟨(by exact_mod_cast (h j).1).trans_lt hxj.1,
      hxj.2.trans_le (by exact_mod_cast (h j).2)⟩

/-- Actual endpoint cuts from all parents meeting P, not merely
the ones ultimately selected or coplanar; degenerate intervals
provide fixed-coordinate cuts. -/
def cutEndpoints (parents:Finset Rect)(P:Rect)(j:Fin 4):Finset ℤ:=
  ({P.lo j,P.hi j}:Finset ℤ)∪
    ((parents.filter (fun Q=>meets P Q)).biUnion
      (fun Q=>({Q.lo j,Q.hi j}:Finset ℤ).filter
        (fun c=>P.lo j≤c ∧ c≤P.hi j)))

theorem meetingEndpoint_mem (parents:Finset Rect)(P Q:Rect)(j:Fin 4)
    (hQ:Q∈parents)(hM:meets P Q)(c:ℤ)
    (hc:c=Q.lo j∨c=Q.hi j)(hl:P.lo j≤c)(hh:c≤P.hi j):
    c∈cutEndpoints parents P j:=by
  classical
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨Q,Finset.mem_filter.mpr ⟨hQ,hM⟩,
    Finset.mem_filter.mpr ⟨by simpa using hc,hl,hh⟩⟩

abbrev CutChoice (parents:Finset Rect)(P:Rect):Type:=
  ∀j:Fin 4,↥(cutEndpoints parents P j)

def validCutPair (parents:Finset Rect)(P:Rect)(q:CutChoice parents P×CutChoice parents P):Prop:=
  ∀j,(q.1 j).val≤(q.2 j).val ∧
    (P.lo j<P.hi j→(q.1 j).val<(q.2 j).val) ∧
    P.lo j≤(q.1 j).val ∧ (q.2 j).val≤P.hi j ∧
    ∀c∈cutEndpoints parents P j,¬((q.1 j).val<c ∧ c<(q.2 j).val)

abbrev CutPieceData (parents:Finset Rect)(P:Rect):Type:=
  {q:CutChoice parents P×CutChoice parents P // validCutPair parents P q}

def realizePiece (parents:Finset Rect)(P:Rect)(q:CutPieceData parents P):Rect:=
  ⟨fun j=>(q.val.1 j).val,fun j=>(q.val.2 j).val,fun j=>(q.property j).1⟩

/-- The actual finite all-consecutive-cut choices of one parent.
Full relative-dimensional pieces only; degenerate coordinates stay fixed. -/
def cutPieces (parents:Finset Rect)(P:Rect):Finset Rect:=by
  classical
  exact Finset.univ.image (realizePiece parents P)

theorem cutPiece_subrect (parents:Finset Rect)(P R:Rect)(h:R∈cutPieces parents P):
    subrect R P:=by
  classical
  obtain ⟨q,_,rfl⟩:=Finset.mem_image.mp h
  exact fun j=>⟨(q.property j).2.2.1,(q.property j).2.2.2.1⟩

theorem cutPiece_active (parents:Finset Rect)(P R:Rect)(h:R∈cutPieces parents P):
    active R=active P:=by
  classical
  refine Finset.Subset.antisymm (subrect_active (cutPiece_subrect parents P R h)) ?_
  obtain ⟨q,_,rfl⟩:=Finset.mem_image.mp h
  intro j hj
  have hp:P.lo j<P.hi j:=by simpa [active] using hj
  simpa [active,realizePiece] using (q.property j).2.1 hp

/-- Every retained finite piece obeys the exact incident cut
condition for EVERY parent meeting its own parent. -/
theorem cutPiece_noIncidentCut (parents:Finset Rect)(P R Q:Rect)
    (h:R∈cutPieces parents P)(hQ:Q∈parents)(hM:meets P Q):
    noInteriorCut R Q:=by
  classical
  obtain ⟨q,_,rfl⟩:=Finset.mem_image.mp h
  intro j
  have hv:=q.property j
  constructor
  · rintro ⟨h1,h2⟩
    exact hv.2.2.2.2 (Q.lo j)
      (meetingEndpoint_mem parents P Q j hQ hM _ (Or.inl rfl)
        (hv.2.2.1.trans h1.le) (h2.le.trans hv.2.2.2.1)) ⟨h1,h2⟩
  · rintro ⟨h1,h2⟩
    exact hv.2.2.2.2 (Q.hi j)
      (meetingEndpoint_mem parents P Q j hQ hM _ (Or.inr rfl)
        (hv.2.2.1.trans h1.le) (h2.le.trans hv.2.2.2.1)) ⟨h1,h2⟩

theorem actualCutPieceIncidentContainment (parents:Finset Rect)(P R Q:Rect)
    (h:R∈cutPieces parents P)(hQ:Q∈parents)(x:Fin 4→ℚ)
    (hx:relInterior R x)(hq:contains Q x):subrect R Q:=by
  have hP:=contains_subrect (cutPiece_subrect parents P R h) (relInterior_contains R x hx)
  exact incidentContainment R Q x
    (cutPiece_noIncidentCut parents P R Q h hQ (commonPoint_meets hP hq)) hx hq

#print axioms actualCutPieceIncidentContainment
end
end XuGap.ActualRepairRectCuts432

namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851
noncomputable section

def coplanar (P Q:Rect):Prop:=
  active P=active Q ∧ ∀j,j∉active P→P.lo j=Q.lo j

theorem coplanar_symm {P Q:Rect}(h:coplanar P Q):coplanar Q P:=by
  refine ⟨h.1.symm,?_⟩
  intro j hj
  exact (h.2 j (by rwa [h.1])).symm

theorem coplanar_trans {P Q S:Rect}(h:coplanar P Q)(h':coplanar Q S):
    coplanar P S:=by
  refine ⟨h.1.trans h'.1,?_⟩
  intro j hj
  exact (h.2 j hj).trans (h'.2 j (by rwa [←h.1]))

theorem sameDim_subrect_plane {R Q:Rect}(h:subrect R Q)(hd:dim R=dim Q):
    coplanar R Q:=by
  have ha:=sameDim_subrect_active h hd
  refine ⟨ha,?_⟩
  intro j hj
  have hnR:¬R.lo j<R.hi j:=by simpa [active] using hj
  have hnQ:¬Q.lo j<Q.hi j:=by
    have hq:j∉active Q:=by rwa [←ha]
    simpa [active] using hq
  have hoR:=R.ordered j
  have hoQ:=Q.ordered j
  have hRQ:=h j
  omega

theorem subrect_antisymm {P Q:Rect}(h:subrect P Q)(h':subrect Q P):P=Q:=by
  cases P with
  | mk plo phi ph =>
    cases Q with
    | mk qlo qhi qh =>
      have hlo:plo=qlo:=by
        funext j
        have a:plo j≤qlo j:=(h' j).1
        have b:qlo j≤plo j:=(h j).1
        exact le_antisymm a b
      have hhi:phi=qhi:=by
        funext j
        have a:phi j≤qhi j:=(h j).2
        have b:qhi j≤phi j:=(h' j).2
        exact le_antisymm a b
      subst qlo
      subst qhi
      rfl

theorem sameParentPieceNoCut (parents:Finset Rect)(P R S:Rect)
    (hR:R∈cutPieces parents P)(hS:S∈cutPieces parents P):
    noInteriorCut R S:=by
  classical
  obtain ⟨r,_,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp hS
  intro j
  exact ⟨(r.property j).2.2.2.2 _ (s.val.1 j).property,
    (r.property j).2.2.2.2 _ (s.val.2 j).property⟩

theorem sameParentOpenPieceUnique (parents:Finset Rect)(P R S:Rect)
    (hR:R∈cutPieces parents P)(hS:S∈cutPieces parents P)
    (x:Fin 4→ℚ)(hx:relInterior R x)(hs:relInterior S x):R=S:=
  subrect_antisymm
    (incidentContainment R S x (sameParentPieceNoCut parents P R S hR hS) hx
      (relInterior_contains S x hs))
    (incidentContainment S R x (sameParentPieceNoCut parents P S R hS hR) hs
      (relInterior_contains R x hx))

/-- Literal original least-ranked parent condition, with local
strict rank separation only for distinct intersecting parents. -/
def retainedPiece (parents:Finset Rect)(rank:Rect→ℕ)(P R:Rect):Prop:=
  P∈parents ∧ R∈cutPieces parents P ∧
  ∀Q∈parents,coplanar P Q→
    (∀x,relInterior R x→relInterior Q x)→rank P≤rank Q

/-- Main same-dimensional disjointness theorem of the actual
descending cut pass: two retained piece interiors meeting imply
identical parent and piece. Extra cuts of a third parent may refine
one side; least rank still prevents duplicates. -/
theorem retainedInteriorsUnique (parents:Finset Rect)(rank:Rect→ℕ)
    (k:ℕ)(hDim:∀P∈parents,dim P=k)
    (hRank:∀P∈parents,∀Q∈parents,meets P Q→rank P=rank Q→P=Q)
    (P Q R S:Rect)(hR:retainedPiece parents rank P R)
    (hS:retainedPiece parents rank Q S)
    (x:Fin 4→ℚ)(hx:relInterior R x)(hs:relInterior S x):
    P=Q ∧ R=S:=by
  have hRP:=cutPiece_subrect parents P R hR.2.1
  have hSQ:=cutPiece_subrect parents Q S hS.2.1
  have hp:=contains_subrect hRP (relInterior_contains R x hx)
  have hq:=contains_subrect hSQ (relInterior_contains S x hs)
  have hM:=commonPoint_meets hp hq
  have hRQ:=actualCutPieceIncidentContainment parents P R Q hR.2.1 hS.1 x hx hq
  have hSP:=actualCutPieceIncidentContainment parents Q S P hS.2.1 hR.1 x hs hp
  have dRP:dim R=dim P:=congrArg Finset.card (cutPiece_active parents P R hR.2.1)
  have dSQ:dim S=dim Q:=congrArg Finset.card (cutPiece_active parents Q S hS.2.1)
  have dPQ:dim P=dim Q:=(hDim P hR.1).trans (hDim Q hS.1).symm
  have dRQ:=dRP.trans dPQ
  have dSP:=dSQ.trans dPQ.symm
  have hPlane:=coplanar_trans (coplanar_symm (sameDim_subrect_plane hRP dRP))
    (sameDim_subrect_plane hRQ dRQ)
  have hA:=hR.2.2 Q hS.1 hPlane (fun y hy=>sameDim_subrect_relInterior hRQ dRQ hy)
  have hB:=hS.2.2 P hR.1 (coplanar_symm hPlane)
    (fun y hy=>sameDim_subrect_relInterior hSP dSP hy)
  have hPQ:=hRank P hR.1 Q hS.1 hM (le_antisymm hA hB)
  subst Q
  exact ⟨rfl,sameParentOpenPieceUnique parents P R S hR.2.1 hS.2.1 x hx hs⟩

#print axioms retainedInteriorsUnique
end
end XuGap.ActualRepairRectCuts432

namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851
noncomputable section

theorem ownLoCut (parents:Finset Rect)(P:Rect)(j:Fin 4):
    P.lo j∈cutEndpoints parents P j:=by simp [cutEndpoints]

theorem ownHiCut (parents:Finset Rect)(P:Rect)(j:Fin 4):
    P.hi j∈cutEndpoints parents P j:=by simp [cutEndpoints]

theorem cutWithinParent (parents:Finset Rect)(P:Rect)(j:Fin 4)(c:ℤ)
    (h:c∈cutEndpoints parents P j):P.lo j≤c∧c≤P.hi j:=by
  classical
  unfold cutEndpoints at h
  rcases Finset.mem_union.mp h with h|h
  · simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact ⟨le_rfl,P.ordered j⟩
    · exact ⟨P.ordered j,le_rfl⟩
  · obtain ⟨Q,_,hq⟩:=Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp hq).2

/-- At a generic point of the parent, its actual consecutive cuts
are greatest endpoint <= coordinate and least endpoint >= coordinate.
No real density/choice of a different rectangle is needed here. -/
def genericInParent (parents:Finset Rect)(P:Rect)(x:Fin 4→ℚ):Prop:=
  relInterior P x ∧
  ∀j,P.lo j<P.hi j→∀c∈cutEndpoints parents P j,x j≠(c:ℚ)

theorem existsActualCutPieceAtGeneric (parents:Finset Rect)(P:Rect)
    (x:Fin 4→ℚ)(hx:genericInParent parents P x):
    ∃R∈cutPieces parents P,relInterior R x:=by
  classical
  let L:=fun j=>(cutEndpoints parents P j).filter (fun c=>(c:ℚ)≤x j)
  let U:=fun j=>(cutEndpoints parents P j).filter (fun c=>x j≤(c:ℚ))
  have hc:=relInterior_contains P x hx.1
  have hL:∀j,(L j).Nonempty:=fun j=>⟨P.lo j,Finset.mem_filter.mpr
    ⟨ownLoCut parents P j,(hc j).1⟩⟩
  have hU:∀j,(U j).Nonempty:=fun j=>⟨P.hi j,Finset.mem_filter.mpr
    ⟨ownHiCut parents P j,(hc j).2⟩⟩
  let l:=fun j=>(L j).max' (hL j)
  let u:=fun j=>(U j).min' (hU j)
  have hl:∀j,l j∈L j:=fun j=>Finset.max'_mem _ _
  have hu:∀j,u j∈U j:=fun j=>Finset.min'_mem _ _
  have hld:∀j,l j∈cutEndpoints parents P j:=fun j=>(Finset.mem_filter.mp (hl j)).1
  have hud:∀j,u j∈cutEndpoints parents P j:=fun j=>(Finset.mem_filter.mp (hu j)).1
  have hxL:∀j,(l j:ℚ)≤x j:=fun j=>(Finset.mem_filter.mp (hl j)).2
  have hxU:∀j,x j≤(u j:ℚ):=fun j=>(Finset.mem_filter.mp (hu j)).2
  let q:CutChoice parents P×CutChoice parents P:=
    (fun j=>⟨l j,hld j⟩,fun j=>⟨u j,hud j⟩)
  have hvalid:validCutPair parents P q:=by
    intro j
    change l j≤u j ∧
      (P.lo j<P.hi j→l j<u j) ∧ P.lo j≤l j ∧ u j≤P.hi j ∧
      ∀c∈cutEndpoints parents P j,¬(l j<c ∧ c<u j)
    refine ⟨by exact_mod_cast (hxL j).trans (hxU j),?_,
      (cutWithinParent parents P j (l j) (hld j)).1,
      (cutWithinParent parents P j (u j) (hud j)).2,?_⟩
    · intro hp
      have hh: (l j:ℚ)<x j:=lt_of_le_of_ne (hxL j)
        (Ne.symm (hx.2 j hp (l j) (hld j)))
      exact_mod_cast hh.trans_le (hxU j)
    · intro c hc' h
      by_cases hcx:(c:ℚ)≤x j
      · have hm:c∈L j:=Finset.mem_filter.mpr ⟨hc',hcx⟩
        exact (not_lt_of_ge (Finset.le_max' _ _ hm)) h.1
      · have hm:c∈U j:=Finset.mem_filter.mpr ⟨hc',(lt_of_not_ge hcx).le⟩
        exact (not_lt_of_ge (Finset.min'_le _ _ hm)) h.2
  let d:CutPieceData parents P:=⟨q,hvalid⟩
  refine ⟨realizePiece parents P d,Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩,?_⟩
  intro j
  change if l j=u j then x j=(l j:ℚ) else (l j:ℚ)<x j ∧ x j<(u j:ℚ)
  by_cases he:l j=u j
  · rw [if_pos he]
    exact le_antisymm (by simpa [he] using hxU j) (hxL j)
  · rw [if_neg he]
    have hP:P.lo j<P.hi j:=by
      have a: P.lo j≤l j:=(cutWithinParent parents P j _ (hld j)).1
      have b: u j≤P.hi j:=(cutWithinParent parents P j _ (hud j)).2
      have hlu:l j≤u j:=by exact_mod_cast (hxL j).trans (hxU j)
      omega
    exact ⟨lt_of_le_of_ne (hxL j) (Ne.symm (hx.2 j hP _ (hld j))),
      lt_of_le_of_ne (hxU j) (hx.2 j hP _ (hud j))⟩

#print axioms existsActualCutPieceAtGeneric
end
end XuGap.ActualRepairRectCuts432
