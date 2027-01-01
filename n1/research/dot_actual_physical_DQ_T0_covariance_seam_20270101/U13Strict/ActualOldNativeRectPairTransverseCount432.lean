import ActualOldNativeRawProtectedFrameL1432

/-! Exact combinatorial n^5 incidence of the actual all-order
stationary rectangle pair bank: fix one signed ordered axial
segment and one true lifted stored edge. Three transverse
endpoint coordinates are forced, leaving five free coordinates.
No modular multiplicity or repeated sample substitution. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators

abbrev ActualStationaryRectPoint432 (n:ℕ):Type:=Fin 4→Fin n

def ActualStationaryPairTransverse432 (n:ℕ)(π:FrameOrder)
    (i:Fin 4)(edge:ActualStationaryRectPoint432 n)
    (ab:ActualStationaryRectPoint432 n×ActualStationaryRectPoint432 n):Prop:=
  ∀j:Fin 4,j≠i→
    if (π.symm j)<(π.symm i) then ab.2 j=edge j else ab.1 j=edge j

def ActualStationaryPairTransverseFiber432 (n:ℕ)(π:FrameOrder)
    (i:Fin 4)(edge:ActualStationaryRectPoint432 n):Type:=
  {ab:ActualStationaryRectPoint432 n×ActualStationaryRectPoint432 n//
    ActualStationaryPairTransverse432 n π i edge ab}

instance (n:ℕ)(π:FrameOrder)(i:Fin 4)(edge:ActualStationaryRectPoint432 n):
    Fintype (ActualStationaryPairTransverseFiber432 n π i edge):=
  by unfold ActualStationaryPairTransverseFiber432; exact Fintype.ofFinite _

def actualStationaryPairTransverseFree432 (n:ℕ)(π:FrameOrder)
    (i:Fin 4)(edge:ActualStationaryRectPoint432 n):
    ActualStationaryPairTransverseFiber432 n π i edge ↪
      (Fin n×ActualStationaryRectPoint432 n) where
  toFun ab:=(ab.val.1 i,fun j=>
    if j=i then ab.val.2 j else
      if π.symm j<π.symm i then ab.val.1 j else ab.val.2 j)
  inj' :=by
    intro ab cd he
    apply Subtype.ext
    apply Prod.ext
    · funext j
      by_cases hj:j=i
      · subst j
        exact congrArg Prod.fst he
      · by_cases hBefore:π.symm j<π.symm i
        · have h:=congrFun (congrArg Prod.snd he) j
          simpa [hj,hBefore] using h
        · have h1:=ab.property j hj
          have h2:=cd.property j hj
          simp only [hBefore,if_false] at h1 h2
          exact h1.trans h2.symm
    · funext j
      by_cases hj:j=i
      · subst j
        have h:=congrFun (congrArg Prod.snd he) i
        simpa using h
      · by_cases hBefore:π.symm j<π.symm i
        · have h1:=ab.property j hj
          have h2:=cd.property j hj
          simp only [hBefore,if_true] at h1 h2
          exact h1.trans h2.symm
        · have h:=congrFun (congrArg Prod.snd he) j
          simpa [hj,hBefore] using h

theorem actualStationaryPairTransverseCount432 (n:ℕ)(π:FrameOrder)
    (i:Fin 4)(edge:ActualStationaryRectPoint432 n):
    Fintype.card (ActualStationaryPairTransverseFiber432 n π i edge)≤n^5:=by
  have h:=Fintype.card_le_of_injective
    (actualStationaryPairTransverseFree432 n π i edge)
    (actualStationaryPairTransverseFree432 n π i edge).injective
  exact h.trans_eq (by simp [ActualStationaryRectPoint432,Fintype.card_prod,Fintype.card_fun];ring)

/-- The actual lifted stored edge along an ordered coordinate
segment: earlier transverse directions have reached the target,
later ones are still at the source. The axial stored coordinate
is the predecessor for positive orientation, lower endpoint
for the negative read. -/
def actualOrderedRectSegmentEdge432 (n:ℕ)(π:FrameOrder)(i:Fin 4)
    (a b:ActualStationaryRectPoint432 n)(t:Fin n):ActualStationaryRectPoint432 n:=
  fun j=>if j=i then t else if π.symm j<π.symm i then b j else a j

theorem actualOrderedRectSegmentEdgeTransverse432 (n:ℕ)(π:FrameOrder)(i:Fin 4)
    (a b:ActualStationaryRectPoint432 n)(t:Fin n):
    ActualStationaryPairTransverse432 n π i (actualOrderedRectSegmentEdge432 n π i a b t) (a,b):=by
  intro j hj
  unfold actualOrderedRectSegmentEdge432
  by_cases h:π.symm j<π.symm i <;> simp [hj,h]

/-- Any actual fixed lifted edge hit in this ordered segment
has a unique axial stored index, so no extra n factor. -/
theorem actualOrderedRectSegmentAxialUnique432 (n:ℕ)(π:FrameOrder)(i:Fin 4)
    (a b:ActualStationaryRectPoint432 n)(edge:ActualStationaryRectPoint432 n)
    (t:Fin n)(h:actualOrderedRectSegmentEdge432 n π i a b t=edge):
    t=edge i:=by
  have hi:=congrFun h i
  simpa [actualOrderedRectSegmentEdge432] using hi

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualStationaryPairTransverseCount432

