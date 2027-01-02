import Step05ActualOriginalRepairDescendingIncidence432

/-! Actual descending geometry in one common lifted chart: rank
separation on each exact pass, unique owner, and lower stratum
containment. Not yet whole-period CellComplex registration. -/
namespace XuGap.ActualRepairRectCuts432
noncomputable section

theorem subrect_trans432 {A B C:Rect}(h:subrect A B)(h':subrect B C):subrect A C:=
  fun j=>⟨(h' j).1.trans (h j).1,(h j).2.trans (h' j).2⟩

def actualLiftPassRankGood432 (parents:Finset Rect)(rank:Rect → ℕ):Prop:=
  ∀P∈parents,∀Q∈parents,meets P Q → rank P=rank Q → P=Q

def actualLiftAllRankGood432 (rank:Rect → ℕ):ℕ → Finset Rect → Prop
  | 0,_=>True
  | k+1,parents=>
    actualLiftPassRankGood432 parents rank ∧
      actualLiftAllRankGood432 rank k
        ((actualLiftRetainAll432 parents rank).biUnion actualFacets432)

theorem actualFacetNotInterior432 (S F:Rect)(hF:F∈actualFacets432 S)
    (x:Fin 4 → ℚ)(hS:relInterior S x)(hx:contains F x):False:=by
  classical
  obtain ⟨⟨j,b⟩,hjb,rfl⟩:=Finset.mem_image.mp hF
  have hj:j∈active S:=(Finset.mem_product.mp hjb).1
  have hpos:S.lo j<S.hi j:=by simpa [active] using hj
  have hS':=(hS j)
  rw [if_neg (ne_of_lt hpos)] at hS'
  have hF':=hx j
  cases b <;> simp [freezeFacet432] at hF' <;> linarith

theorem actualFacetInParent432 (S F:Rect)(hF:F∈actualFacets432 S):subrect F S:=by
  classical
  obtain ⟨⟨j,b⟩,_,rfl⟩:=Finset.mem_image.mp hF
  exact freezeFacet_subrect432 S j b

/-- Each retained descendant lies in an actual parent, not an
enlarged bounding box. -/
theorem actualLiftDescendantParent432 (rank:Rect → ℕ):
    ∀k (parents:Finset Rect)(R:Rect),R∈actualLiftDescend432 rank k parents → 
      ∃P∈parents,subrect R P:=by
  classical
  intro k
  induction k with
  | zero =>simp [actualLiftDescend432]
  | succ k ih =>
    intro parents R hR
    rcases Finset.mem_union.mp hR with hr|hr
    · obtain ⟨P,hP,hR'⟩:=Finset.mem_biUnion.mp hr
      exact ⟨P,hP,cutPiece_subrect parents P R (Finset.mem_filter.mp hR').1⟩
    · obtain ⟨F,hF,hRF⟩:=ih _ R hr
      obtain ⟨S,hS,hFS⟩:=Finset.mem_biUnion.mp hF
      obtain ⟨P,hP,hSP⟩:=Finset.mem_biUnion.mp hS
      exact ⟨P,hP,subrect_trans432 hRF (subrect_trans432
        (actualFacetInParent432 S F hFS)
        (cutPiece_subrect parents P S (Finset.mem_filter.mp hSP).1))⟩

theorem actualLiftFacetsDim432 (parents:Finset Rect)(rank:Rect → ℕ)
    (k:ℕ)(hd:∀P∈parents,dim P=k+1):
    ∀F∈(actualLiftRetainAll432 parents rank).biUnion actualFacets432,dim F=k:=by
  classical
  intro F hF
  obtain ⟨S,hS,hFS⟩:=Finset.mem_biUnion.mp hF
  obtain ⟨⟨j,b⟩,hjb,rfl⟩:=Finset.mem_image.mp hFS
  exact (freezeFacet_dim432 S j b (Finset.mem_product.mp hjb).1).trans
    (by rw [actualRetainAllDim432 parents rank (k+1) hd S hS];omega)

theorem actualDimZeroNoFacet432 (parents:Finset Rect)(rank:Rect → ℕ)
    (hd:∀P∈parents,dim P=0):
    (actualLiftRetainAll432 parents rank).biUnion actualFacets432=∅:=by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro F hF
  obtain ⟨S,hS,hFS⟩:=Finset.mem_biUnion.mp hF
  obtain ⟨⟨j,b⟩,hjb,_⟩:=Finset.mem_image.mp hFS
  have hj:j∈active S:=(Finset.mem_product.mp hjb).1
  have hh:0<(active S).card:=Finset.card_pos.mpr ⟨j,hj⟩
  have hz:=actualRetainAllDim432 parents rank 0 hd S hS
  change (active S).card=0 at hz
  omega

/-- Relative interiors of all actual retained dimensions are
disjoint. Later cells lie in an actual facet of some earlier piece;
same-pass interior-vs-closure uniqueness then excludes the later
point from every earlier interior. -/
theorem actualLiftGlobalOwnerUnique432 (rank:Rect → ℕ):
    ∀k (parents:Finset Rect), (∀P∈parents,dim P=k) → 
      actualLiftAllRankGood432 rank (k+1) parents → 
      ∀R S,R∈actualLiftDescend432 rank (k+1) parents → 
        S∈actualLiftDescend432 rank (k+1) parents → 
        ∀x,relInterior R x → relInterior S x → R=S:=by
  classical
  intro k
  induction k with
  | zero =>
    intro parents hd hg R S hR hS x hx hs
    have hR':R∈actualLiftRetainAll432 parents rank:=by
      simpa [actualLiftDescend432] using hR
    have hS':S∈actualLiftRetainAll432 parents rank:=by
      simpa [actualLiftDescend432] using hS
    obtain ⟨P,_,hRP⟩:=Finset.mem_biUnion.mp hR'
    obtain ⟨Q,_,hSQ⟩:=Finset.mem_biUnion.mp hS'
    exact (retainedInteriorsUnique parents rank 0 hd hg.1 P Q R S
      (Finset.mem_filter.mp hRP).2 (Finset.mem_filter.mp hSQ).2 x hx hs).2
  | succ k ih =>
    intro parents hd hg R S hR hS x hx hs
    let Rs:=actualLiftRetainAll432 parents rank
    let Fs:=Rs.biUnion actualFacets432
    have hR':R∈Rs ∨ R∈actualLiftDescend432 rank (k+1) Fs:=Finset.mem_union.mp hR
    have hS':S∈Rs ∨ S∈actualLiftDescend432 rank (k+1) Fs:=Finset.mem_union.mp hS
    have cross:∀A B,A∈Rs → B∈actualLiftDescend432 rank (k+1) Fs → 
        relInterior A x → relInterior B x → False:=by
      intro A B ha hb hxa hxb
      obtain ⟨F,hF,hBF⟩:=actualLiftDescendantParent432 rank (k+1) Fs B hb
      obtain ⟨C,hC,hFC⟩:=Finset.mem_biUnion.mp hF
      obtain ⟨P,_,hAP⟩:=Finset.mem_biUnion.mp ha
      obtain ⟨Q,_,hCQ⟩:=Finset.mem_biUnion.mp hC
      have hxF:=contains_subrect hBF (relInterior_contains B x hxb)
      have hxC:=contains_subrect (actualFacetInParent432 C F hFC) hxF
      have hAC: A=C:=(actualRetainedInteriorClosureUnique432 parents rank (k+1)
        hd hg.1 P Q A C (Finset.mem_filter.mp hAP).2
        (Finset.mem_filter.mp hCQ).2 x hxa hxC).2
      subst C
      exact actualFacetNotInterior432 A F hFC x hxa hxF
    rcases hR' with hR'|hR' <;> rcases hS' with hS'|hS'
    · obtain ⟨P,_,hRP⟩:=Finset.mem_biUnion.mp hR'
      obtain ⟨Q,_,hSQ⟩:=Finset.mem_biUnion.mp hS'
      exact (retainedInteriorsUnique parents rank (k+1) hd hg.1 P Q R S
        (Finset.mem_filter.mp hRP).2 (Finset.mem_filter.mp hSQ).2 x hx hs).2
    · exact False.elim (cross R S hR' hS' hx hs)
    · exact False.elim (cross S R hS' hR' hs hx)
    · exact ih Fs (actualLiftFacetsDim432 parents rank k hd) hg.2 R S hR' hS' x hx hs

/-- Strong descent: original query parent has a genuine relative-
interior owner whose entire closed rectangle lies inside it. -/
theorem actualLiftOwnerContained432 (rank:Rect → ℕ):
    ∀k (parents:Finset Rect),(∀P∈parents,dim P=k) → 
      ∀P∈parents,∀x,contains P x → 
        ∃R∈actualLiftDescend432 rank (k+1) parents,relInterior R x∧subrect R P:=by
  classical
  intro k
  induction k with
  | zero =>
    intro parents hd P hP x hx
    obtain ⟨Q,R,hR,hc,hRP⟩:=actualRetainedPassCoversContained432 parents rank 0 hd P hP x hx
    have hRet:R∈actualLiftRetainAll432 parents rank:=
      Finset.mem_biUnion.mpr ⟨Q,hR.1,Finset.mem_filter.mpr ⟨hR.2.1,hR⟩⟩
    have hdR:=actualRetainAllDim432 parents rank 0 hd R hRet
    refine ⟨R,by simp [actualLiftDescend432,hRet],?_,hRP⟩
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
    obtain ⟨Q,R,hR,hc,hRP⟩:=actualRetainedPassCoversContained432 parents rank (k+1) hd P hP x hx
    let Rs:=actualLiftRetainAll432 parents rank
    let Fs:=Rs.biUnion actualFacets432
    have hRet:R∈Rs:=
      Finset.mem_biUnion.mpr ⟨Q,hR.1,Finset.mem_filter.mpr ⟨hR.2.1,hR⟩⟩
    by_cases hInside:relInterior R x
    · exact ⟨R,by simp [actualLiftDescend432,Rs,hRet],hInside,hRP⟩
    · obtain ⟨F,hF,hFx⟩:=actualBoundaryFacet432 R x hc hInside
      have hFs:F∈Fs:=Finset.mem_biUnion.mpr ⟨R,hRet,hF⟩
      obtain ⟨T,hT,ht,hTF⟩:=ih Fs (actualLiftFacetsDim432 parents rank k hd) F hFs x hFx
      exact ⟨T,(Finset.mem_union_right Rs hT),ht,
        subrect_trans432 hTF (subrect_trans432 (actualFacetInParent432 R F hF) hRP)⟩

/-- Lower-closure for ANY already retained cell. Either the query
point lies inside it, or it lies in an actual facet; the recursive
owner contained in that facet has strictly lower dimension.
Owner uniqueness then identifies any externally supplied owner. -/
theorem actualLiftCellClosureOwner432 (rank:Rect → ℕ):
    ∀k (parents:Finset Rect),(∀P∈parents,dim P=k) → 
      actualLiftAllRankGood432 rank (k+1) parents → 
      ∀C R,C∈actualLiftDescend432 rank (k+1) parents → 
        R∈actualLiftDescend432 rank (k+1) parents → 
        ∀x,contains C x → relInterior R x → 
          subrect R C∧(R≠C → dim R<dim C):=by
  classical
  intro k
  induction k with
  | zero =>
    intro parents hd hg C R hC hR x hx hr
    have hC':C∈actualLiftRetainAll432 parents rank:=by simpa [actualLiftDescend432] using hC
    have hR':R∈actualLiftRetainAll432 parents rank:=by simpa [actualLiftDescend432] using hR
    obtain ⟨P,_,hRP⟩:=Finset.mem_biUnion.mp hR'
    obtain ⟨Q,_,hCQ⟩:=Finset.mem_biUnion.mp hC'
    have hEq: R=C:=(actualRetainedInteriorClosureUnique432 parents rank 0 hd hg.1
      P Q R C (Finset.mem_filter.mp hRP).2 (Finset.mem_filter.mp hCQ).2 x hr hx).2
    subst R
    exact ⟨fun _=>⟨le_rfl,le_rfl⟩,fun h=>False.elim (h rfl)⟩
  | succ k ih =>
    intro parents hd hg C R hC hR x hx hr
    let Rs:=actualLiftRetainAll432 parents rank
    let Fs:=Rs.biUnion actualFacets432
    have hC':C∈Rs∨C∈actualLiftDescend432 rank (k+1) Fs:=Finset.mem_union.mp hC
    rcases hC' with hC'|hC'
    · by_cases hcx:relInterior C x
      · have hEq:=actualLiftGlobalOwnerUnique432 rank (k+1) parents hd hg R C hR hC x hr hcx
        subst R
        exact ⟨fun _=>⟨le_rfl,le_rfl⟩,fun h=>False.elim (h rfl)⟩
      · obtain ⟨F,hF,hFx⟩:=actualBoundaryFacet432 C x hx hcx
        have hFs:F∈Fs:=Finset.mem_biUnion.mpr ⟨C,hC',hF⟩
        obtain ⟨T,hT,ht,hTF⟩:=actualLiftOwnerContained432 rank k Fs
          (actualLiftFacetsDim432 parents rank k hd) F hFs x hFx
        have hT':T∈actualLiftDescend432 rank (k+2) parents:=by
          exact Finset.mem_union_right Rs hT
        have hEq:=actualLiftGlobalOwnerUnique432 rank (k+1) parents hd hg R T hR hT' x hr ht
        subst T
        have hTC:=subrect_trans432 hTF (actualFacetInParent432 C F hF)
        have hdimRF:dim R≤dim F:=Finset.card_le_card (subrect_active hTF)
        have hdimF:dim F=k:=actualLiftFacetsDim432 parents rank k hd F hFs
        have hdimC:dim C=k+1:=actualRetainAllDim432 parents rank (k+1) hd C hC'
        exact ⟨hTC,fun _=>by omega⟩
    · -- The lower descendant hierarchy already covers C closure.
      -- Obtain its internal owner, then use global uniqueness.
      have hLowerOwner:∃T∈actualLiftDescend432 rank (k+1) Fs,
          relInterior T x:=by
        obtain ⟨F,hF,hCF⟩:=actualLiftDescendantParent432 rank (k+1) Fs C hC'
        exact actualLiftDescendingOwnerExists432 rank k Fs
          (actualLiftFacetsDim432 parents rank k hd) F hF x (contains_subrect hCF hx)
      obtain ⟨T,hT,ht⟩:=hLowerOwner
      have hT':T∈actualLiftDescend432 rank (k+2) parents:=by
        exact Finset.mem_union_right Rs hT
      have hEq:=actualLiftGlobalOwnerUnique432 rank (k+1) parents hd hg R T hR hT' x hr ht
      subst T
      exact ih Fs (actualLiftFacetsDim432 parents rank k hd) hg.2 C R hC' hT x hx ht

#print axioms actualLiftGlobalOwnerUnique432
#print axioms actualLiftCellClosureOwner432
end
end XuGap.ActualRepairRectCuts432
