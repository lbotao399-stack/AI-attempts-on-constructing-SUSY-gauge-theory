import Step05ActualOriginalRepairParentWindow432
import Step05ActualOriginalPeriodicRectCoherence432

/-! Translation equivariance of the original integer-endpoint cuts,
retained piece tests, dimensions and actual facets. This is the
last algebra before finite common-window periodic patch matching. -/
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851
noncomputable section

def shiftPoint432 (x:Fin 4 → ℚ)(t:Index):Fin 4 → ℚ:=fun j=>x j+(t j:ℚ)

theorem shiftRectLoHi432 (P Q:Rect)(t:Index)
    (h:shiftRect432 P t=shiftRect432 Q t):P=Q:=by
  apply subrect_antisymm
  all_goals
    intro j
    have hl:=congrFun (congrArg Rect.lo h) j
    have hu:=congrFun (congrArg Rect.hi h) j
    change P.lo j+t j=Q.lo j+t j at hl
    change P.hi j+t j=Q.hi j+t j at hu
    omega

theorem shiftRectInverse432 (P:Rect)(t:Index):
    shiftRect432 (shiftRect432 P t) (-t)=P:=by
  apply subrect_antisymm
  all_goals intro j;simp [shiftRect432,Pi.neg_apply]

theorem shiftRectActive432 (P:Rect)(t:Index):
    active (shiftRect432 P t)=active P:=by
  classical
  ext j
  simp [active,shiftRect432]

theorem shiftRectContains432 (P:Rect)(x:Fin 4 → ℚ)(t:Index):
    contains (shiftRect432 P t) (shiftPoint432 x t)↔contains P x:=by
  unfold contains
  simp [shiftRect432,shiftPoint432,Int.cast_add]

theorem shiftRectInterior432 (P:Rect)(x:Fin 4 → ℚ)(t:Index):
    relInterior (shiftRect432 P t) (shiftPoint432 x t)↔relInterior P x:=by
  unfold relInterior
  simp [shiftRect432,shiftPoint432,Int.cast_add]

theorem shiftRectSubrect432 (P Q:Rect)(t:Index):
    subrect (shiftRect432 P t) (shiftRect432 Q t)↔subrect P Q:=by
  simp [subrect,shiftRect432]

theorem shiftRectMeets432 (P Q:Rect)(t:Index):
    meets (shiftRect432 P t) (shiftRect432 Q t)↔meets P Q:=by
  simp [meets,shiftRect432]

theorem shiftRectCoplanar432 (P Q:Rect)(t:Index):
    coplanar (shiftRect432 P t) (shiftRect432 Q t)↔coplanar P Q:=by
  unfold coplanar
  rw [shiftRectActive432,shiftRectActive432]
  simp [shiftRect432]

def shiftParentList432 (parents:Finset Rect)(t:Index):Finset Rect:=
  parents.image (fun P=>shiftRect432 P t)

theorem shiftParentMem432 (parents:Finset Rect)(P:Rect)(t:Index):
    shiftRect432 P t∈shiftParentList432 parents t↔P∈parents:=by
  classical
  constructor
  · intro h
    obtain ⟨Q,hQ,he⟩:=Finset.mem_image.mp h
    rwa [shiftRectLoHi432 Q P t he] at hQ
  · intro h
    exact Finset.mem_image.mpr ⟨P,h,rfl⟩

theorem actualCutEndpointCharacter432 (parents:Finset Rect)(P:Rect)(j:Fin 4)(c:ℤ):
    c∈cutEndpoints parents P j↔
      (c=P.lo j∨c=P.hi j)∨
      ∃Q∈parents,meets P Q∧(c=Q.lo j∨c=Q.hi j)∧P.lo j≤c∧c≤P.hi j:=by
  classical
  simp only [cutEndpoints,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_biUnion,Finset.mem_filter,true_and,exists_prop,and_assoc]

theorem actualCutEndpointShift432 (parents:Finset Rect)(P:Rect)(t:Index)(j:Fin 4)(c:ℤ):
    c+t j∈cutEndpoints (shiftParentList432 parents t) (shiftRect432 P t) j↔
      c∈cutEndpoints parents P j:=by
  classical
  rw [actualCutEndpointCharacter432,actualCutEndpointCharacter432]
  constructor
  · intro h
    rcases h with h|⟨Q,hQ,hM,hE,hL,hU⟩
    · left;simpa [shiftRect432] using h
    · obtain ⟨Q0,hQ0,rfl⟩:=Finset.mem_image.mp hQ
      exact Or.inr ⟨Q0,hQ0,(shiftRectMeets432 P Q0 t).mp hM,
        by simpa [shiftRect432] using hE,by simpa [shiftRect432] using hL,
        by simpa [shiftRect432] using hU⟩
  · intro h
    rcases h with h|⟨Q,hQ,hM,hE,hL,hU⟩
    · left;simpa [shiftRect432] using h
    · exact Or.inr ⟨shiftRect432 Q t,(shiftParentMem432 parents Q t).mpr hQ,
        (shiftRectMeets432 P Q t).mpr hM,by simpa [shiftRect432] using hE,
        by simpa [shiftRect432] using hL,by simpa [shiftRect432] using hU⟩

theorem actualCutPieceShift432 (parents:Finset Rect)(P R:Rect)(t:Index):
    shiftRect432 R t∈cutPieces (shiftParentList432 parents t) (shiftRect432 P t)↔
      R∈cutPieces parents P:=by
  classical
  rw [actualCutPieceEndpointCharacter432,actualCutPieceEndpointCharacter432]
  simp only [shiftRectSubrect432,shiftRectActive432]
  refine and_congr_right' (and_congr_right' ?_)
  constructor
  · intro h j
    have hj:=h j
    change R.lo j+t j∈_ ∧ R.hi j+t j∈_ ∧ _ at hj
    refine ⟨(actualCutEndpointShift432 parents P t j _).mp hj.1,
      (actualCutEndpointShift432 parents P t j _).mp hj.2.1,?_⟩
    intro c hc hmid
    exact hj.2.2 (c+t j) ((actualCutEndpointShift432 parents P t j _).mpr hc)
      (by simpa [shiftRect432] using hmid)
  · intro h j
    have hj:=h j
    change R.lo j+t j∈_ ∧ R.hi j+t j∈_ ∧ _
    refine ⟨(actualCutEndpointShift432 parents P t j _).mpr hj.1,
      (actualCutEndpointShift432 parents P t j _).mpr hj.2.1,?_⟩
    intro c hc hmid
    let c0:=c-t j
    have he:c0+t j=c:=by dsimp [c0];omega
    rw [←he] at hc hmid
    exact hj.2.2 c0 ((actualCutEndpointShift432 parents P t j _).mp hc)
      (by simpa [shiftRect432] using hmid)

theorem actualShiftPointInverse432 (x:Fin 4 → ℚ)(t:Index):
    shiftPoint432 (shiftPoint432 x t) (-t)=x:=by
  funext j;simp [shiftPoint432,Pi.neg_apply,Int.cast_neg]

theorem actualInteriorImplicationShift432 (P R:Rect)(t:Index):
    (∀x,relInterior (shiftRect432 R t) x → relInterior (shiftRect432 P t) x)↔
      (∀x,relInterior R x → relInterior P x):=by
  constructor
  · intro h x hx
    exact (shiftRectInterior432 P x t).mp (h _ ((shiftRectInterior432 R x t).mpr hx))
  · intro h y hy
    let x:=shiftPoint432 y (-t)
    have hxy:shiftPoint432 x t=y:=by simpa using actualShiftPointInverse432 y (-t)
    have hx:relInterior R x:=(shiftRectInterior432 R x t).mp (by rwa [hxy])
    have hp:relInterior (shiftRect432 P t) (shiftPoint432 x t):=
      (shiftRectInterior432 P x t).mpr (h x hx)
    rwa [hxy] at hp

theorem actualRetainedPieceShift432 (parents:Finset Rect)(rank:Rect → ℕ)(P R:Rect)(t:Index)
    (hrank:∀Q,rank (shiftRect432 Q t)=rank Q):
    retainedPiece (shiftParentList432 parents t) rank (shiftRect432 P t) (shiftRect432 R t)↔
      retainedPiece parents rank P R:=by
  classical
  constructor
  · intro h
    refine ⟨(shiftParentMem432 parents P t).mp h.1,
      (actualCutPieceShift432 parents P R t).mp h.2.1,?_⟩
    intro Q hQ hp hRel
    have hh:=h.2.2 (shiftRect432 Q t) ((shiftParentMem432 parents Q t).mpr hQ)
      ((shiftRectCoplanar432 P Q t).mpr hp)
      ((actualInteriorImplicationShift432 Q R t).mpr hRel)
    simpa [hrank] using hh
  · intro h
    refine ⟨(shiftParentMem432 parents P t).mpr h.1,
      (actualCutPieceShift432 parents P R t).mpr h.2.1,?_⟩
    intro Q hQ hp hRel
    obtain ⟨Q0,hQ0,rfl⟩:=Finset.mem_image.mp hQ
    have hh:=h.2.2 Q0 hQ0 ((shiftRectCoplanar432 P Q0 t).mp hp)
      ((actualInteriorImplicationShift432 Q0 R t).mp hRel)
    simpa [hrank] using hh

theorem actualFreezeFacetShift432 (P:Rect)(t:Index)(j:Fin 4)(b:Bool):
    freezeFacet432 (shiftRect432 P t) j b=shiftRect432 (freezeFacet432 P j b) t:=by
  apply subrect_antisymm
  all_goals intro i;by_cases he:i=j <;> cases b <;> simp [freezeFacet432,shiftRect432,he]

#print axioms actualCutPieceShift432
#print axioms actualRetainedPieceShift432
#print axioms actualFreezeFacetShift432
end
end XuGap.ActualRepairRectCuts432
