import Step05ActualOriginalRepairGenericCoverage432
import Step05ActualOriginalRepairPeriodicCells432

/-! Descending actual cut pass: closed coverage, no interior of a
retained full-dimensional piece meets closure of another retained
piece in the same pass, and boundary descent enters exactly an
original facet. For the periodic wrapper these theorems must be
applied in common genuine local lifts; period coherence remains a
separate source obligation. -/
namespace XuGap.ActualRepairRectCuts432
noncomputable section

theorem samePlaneInteriorClosureCommonInterior432
    (R S:Rect)(x:Fin 4→ℚ)(hPlane:coplanar R S)
    (hx:relInterior R x)(hs:contains S x):
    ∃y,relInterior R y∧relInterior S y:=by
  classical
  let y:=fun j=>
    if R.lo j=R.hi j then (R.lo j:ℚ) else
      ((max (R.lo j) (S.lo j):ℤ)+(min (R.hi j) (S.hi j):ℤ):ℤ)/2
  -- Use explicit rational midpoint instead of integer division.
  let z:Fin 4→ℚ:=fun j=>
    if R.lo j=R.hi j then (R.lo j:ℚ) else
      ((max (R.lo j) (S.lo j):ℤ):ℚ)/2+
        ((min (R.hi j) (S.hi j):ℤ):ℚ)/2
  refine ⟨z,?_,?_⟩
  all_goals
    intro j
    have eR:R.lo j=R.hi j ↔ S.lo j=S.hi j:=by
      have he: (R.lo j<R.hi j)↔(S.lo j<S.hi j):=by
        have h:=congrArg (fun a:Finset (Fin 4)=>j∈a) hPlane.1
        simpa [active] using Iff.of_eq h
      have hro:=R.ordered j
      have hso:=S.ordered j
      omega
    by_cases hR:R.lo j=R.hi j
    · have hS:=eR.mp hR
      have hfix:=hPlane.2 j (by simp [active,hR])
      first
      | simp [z,hR]
      | simp [z,hR,hS,hfix]
    · have hS:¬S.lo j=S.hi j:=fun h=>hR (eR.mpr h)
      have hr:=hx j
      rw [if_neg hR] at hr
      have hsr:=hs j
      have hposR:R.lo j<R.hi j:=lt_of_le_of_ne (R.ordered j) hR
      have hposS:S.lo j<S.hi j:=lt_of_le_of_ne (S.ordered j) hS
      have hRS:R.lo j<S.hi j:=by exact_mod_cast hr.1.trans_le hsr.2
      have hSR:S.lo j<R.hi j:=by exact_mod_cast hsr.1.trans_lt hr.2
      have hgap:max (R.lo j) (S.lo j)<min (R.hi j) (S.hi j):=
        max_lt_iff.mpr ⟨lt_min hposR hRS,lt_min hSR hposS⟩
      have hq:((max (R.lo j) (S.lo j):ℤ):ℚ)<
          ((min (R.hi j) (S.hi j):ℤ):ℚ):=by exact_mod_cast hgap
      have hzL:((max (R.lo j) (S.lo j):ℤ):ℚ)<z j:=by
        simp [z,hR]
        linarith
      have hzU:z j<((min (R.hi j) (S.hi j):ℤ):ℚ):=by
        simp [z,hR]
        linarith
      have hRL:(R.lo j:ℚ)≤((max (R.lo j) (S.lo j):ℤ):ℚ):=by exact_mod_cast le_max_left (R.lo j) (S.lo j)
      have hSL:(S.lo j:ℚ)≤((max (R.lo j) (S.lo j):ℤ):ℚ):=by exact_mod_cast le_max_right (R.lo j) (S.lo j)
      have hRU:((min (R.hi j) (S.hi j):ℤ):ℚ)≤(R.hi j:ℚ):=by exact_mod_cast min_le_left (R.hi j) (S.hi j)
      have hSU:((min (R.hi j) (S.hi j):ℤ):ℚ)≤(S.hi j:ℚ):=by exact_mod_cast min_le_right (R.hi j) (S.hi j)
      first
      | rw [if_neg hR];exact ⟨hRL.trans_lt hzL,hzU.trans_le hRU⟩
      | rw [if_neg hS];exact ⟨hSL.trans_lt hzL,hzU.trans_le hSU⟩

/-- Same-pass interior versus closure is stronger than merely
disjoint relative interiors. All actual meeting parent endpoints
are already cuts, so a meeting closure forces equal planes and
then an interior/interior overlap. -/
theorem actualRetainedInteriorClosureUnique432
    (parents:Finset Rect)(rank:Rect→ℕ)(k:ℕ)
    (hDim:∀P∈parents,dim P=k)
    (hRank:∀P∈parents,∀Q∈parents,meets P Q→rank P=rank Q→P=Q)
    (P Q R S:Rect)(hR:retainedPiece parents rank P R)
    (hS:retainedPiece parents rank Q S)
    (x:Fin 4→ℚ)(hx:relInterior R x)(hs:contains S x):
    P=Q∧R=S:=by
  have hSQ:=cutPiece_subrect parents Q S hS.2.1
  have hqx:=contains_subrect hSQ hs
  have hRQ:=actualCutPieceIncidentContainment parents P R Q hR.2.1 hS.1 x hx hqx
  have dR:dim R=k:=(congrArg Finset.card
    (cutPiece_active parents P R hR.2.1)).trans (hDim P hR.1)
  have dQ:dim Q=k:=hDim Q hS.1
  have dS:dim S=dim Q:=congrArg Finset.card (cutPiece_active parents Q S hS.2.1)
  have hPlane:=coplanar_trans (sameDim_subrect_plane hRQ (dR.trans dQ.symm))
    (coplanar_symm (sameDim_subrect_plane hSQ dS))
  obtain ⟨y,hyR,hyS⟩:=samePlaneInteriorClosureCommonInterior432 R S x hPlane hx hs
  exact retainedInteriorsUnique parents rank k hDim hRank P Q R S hR hS y hyR hyS

/-- If an integer rectangular cell point is not relative-interior,
one positive coordinate is exactly a true endpoint. Its matching
actual facet contains it. -/
theorem actualBoundaryFacet432 (R:Rect)(x:Fin 4→ℚ)
    (hx:contains R x)(hn:¬relInterior R x):
    ∃Q∈actualFacets432 R,contains Q x:=by
  classical
  have hj:∃j,¬(if R.lo j=R.hi j then x j=(R.lo j:ℚ)
    else (R.lo j:ℚ)<x j ∧ x j<(R.hi j:ℚ)):=by
    by_contra h
    apply hn
    intro j
    by_contra h'
    exact h ⟨j,h'⟩
  obtain ⟨j,hj⟩:=hj
  have hne:R.lo j≠R.hi j:=by
    intro he
    apply hj
    rw [if_pos he]
    exact le_antisymm (by simpa [he] using (hx j).2) (hx j).1
  rw [if_neg hne] at hj
  have hpos:R.lo j<R.hi j:=lt_of_le_of_ne (R.ordered j) hne
  have hActive:j∈active R:=by simp [active,hpos]
  have hEdge:x j=(R.lo j:ℚ) ∨ x j=(R.hi j:ℚ):=by
    by_contra h
    apply hj
    exact ⟨lt_of_le_of_ne (hx j).1 (fun e=>h (Or.inl e.symm)),
      lt_of_le_of_ne (hx j).2 (fun e=>h (Or.inr e))⟩
  cases hEdge with
  | inl hlo =>
    refine ⟨freezeFacet432 R j false,Finset.mem_image.mpr
      ⟨(j,false),Finset.mem_product.mpr ⟨hActive,Finset.mem_univ _⟩,rfl⟩,?_⟩
    intro i
    by_cases he:i=j
    · subst i;simp [freezeFacet432,hlo]
    · simpa [freezeFacet432,he] using hx i
  | inr hhi =>
    refine ⟨freezeFacet432 R j true,Finset.mem_image.mpr
      ⟨(j,true),Finset.mem_product.mpr ⟨hActive,Finset.mem_univ _⟩,rfl⟩,?_⟩
    intro i
    by_cases he:i=j
    · subst i;simp [freezeFacet432,hhi]
    · simpa [freezeFacet432,he] using hx i

/-- Genuine finite pass and descent in one common lifted chart. -/
def actualLiftRetainAll432 (parents:Finset Rect)(rank:Rect→ℕ):Finset Rect:=by
  classical
  exact parents.biUnion (fun P=>(cutPieces parents P).filter
    (retainedPiece parents rank P))

def actualLiftDescend432 (rank:Rect→ℕ):ℕ→Finset Rect→Finset Rect
  | 0,_=>∅
  | k+1,parents=>
    let retained:=actualLiftRetainAll432 parents rank
    retained ∪ actualLiftDescend432 rank k (retained.biUnion actualFacets432)

theorem actualRetainAllDim432 (parents:Finset Rect)(rank:Rect→ℕ)
    (k:ℕ)(hd:∀P∈parents,dim P=k)
    (R:Rect)(hR:R∈actualLiftRetainAll432 parents rank):dim R=k:=by
  classical
  obtain ⟨P,hP,hR⟩:=Finset.mem_biUnion.mp hR
  exact (congrArg Finset.card (cutPiece_active parents P R (Finset.mem_filter.mp hR).1)).trans (hd P hP)

/-- Every point of a parent belongs to the *relative interior*
of some retained descendant, not merely a closed rectangle.
At dim0 a boundary is impossible; otherwise descend precisely
through actual facets and preserve finite recursion. -/
theorem actualLiftDescendingOwnerExists432 (rank:Rect→ℕ):
    ∀k (parents:Finset Rect), (∀P∈parents,dim P=k)→
      ∀P∈parents,∀x,contains P x→
        ∃R∈actualLiftDescend432 rank (k+1) parents,relInterior R x:=by
  classical
  intro k
  induction k with
  | zero =>
    intro parents hd P hP x hx
    obtain ⟨Q,R,hR,hc⟩:=actualRetainedPassCovers432 parents rank 0 hd P hP x hx
    have hRet:R∈actualLiftRetainAll432 parents rank:=
      Finset.mem_biUnion.mpr ⟨Q,hR.1,Finset.mem_filter.mpr ⟨hR.2.1,hR⟩⟩
    have hdR:=actualRetainAllDim432 parents rank 0 hd R hRet
    refine ⟨R,by simp [actualLiftDescend432,hRet],?_⟩
    intro j
    have he:R.lo j=R.hi j:=by
      by_contra h
      have hj:j∈active R:=by simp [active,lt_of_le_of_ne (R.ordered j) h]
      have hp:0<(active R).card:=Finset.card_pos.mpr ⟨j,hj⟩
      change (active R).card=0 at hdR
      omega
    rw [if_pos he]
    exact le_antisymm (by simpa [he] using (hc j).2) (hc j).1
  | succ k ih =>
    intro parents hd P hP x hx
    obtain ⟨Q,R,hR,hc⟩:=actualRetainedPassCovers432 parents rank (k+1) hd P hP x hx
    let Rs:=actualLiftRetainAll432 parents rank
    have hRet:R∈Rs:=
      Finset.mem_biUnion.mpr ⟨Q,hR.1,Finset.mem_filter.mpr ⟨hR.2.1,hR⟩⟩
    by_cases hInside:relInterior R x
    · exact ⟨R,by simp [actualLiftDescend432,Rs,hRet],hInside⟩
    · obtain ⟨F,hF,hFx⟩:=actualBoundaryFacet432 R x hc hInside
      let Fs:=Rs.biUnion actualFacets432
      have hFs:F∈Fs:=Finset.mem_biUnion.mpr ⟨R,hRet,hF⟩
      have hDimF:∀F∈Fs,dim F=k:=by
        intro F hF
        obtain ⟨S,hS,hFS⟩:=Finset.mem_biUnion.mp hF
        obtain ⟨⟨j,b⟩,hjb,rfl⟩:=Finset.mem_image.mp hFS
        exact (freezeFacet_dim432 S j b (Finset.mem_product.mp hjb).1).trans
          (by rw [actualRetainAllDim432 parents rank (k+1) hd S hS];omega)
      obtain ⟨T,hT,ht⟩:=ih Fs hDimF F hFs x hFx
      exact ⟨T,by simp [actualLiftDescend432,Rs,Fs,hT],ht⟩

#print axioms actualRetainedInteriorClosureUnique432
#print axioms actualLiftDescendingOwnerExists432
end
end XuGap.ActualRepairRectCuts432
