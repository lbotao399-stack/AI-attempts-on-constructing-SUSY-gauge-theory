import ActualOrdinaryA0OriginalNativeCenteredRootRead432
/-! Native replay of the exact original pure rectangle incidence
geometry, carrying its literal transverse earlier/later coordinate
and one signed axial stored index. External original physical
matrix/read theorem remains separate. Immutable original sources
ActualOrdinaryPhysicalPairTransverseCount432 blob
3718ff17aac4bf36fd0dea5c813d5a6c4e00efae and
ActualOrdinaryPhysicalPairOccurrence432 blob
caeefde0b504be0fe3d3c5c9412ae8afdd32c661. -/
noncomputable section
namespace Step17Source.Occupied.Marked.NativeRectOccurrence
open scoped BigOperators
abbrev FrameOrder:=Equiv.Perm (Fin 4)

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
    Fintype (ActualStationaryPairTransverseFiber432 n π i edge):=by
  unfold ActualStationaryPairTransverseFiber432
  exact Fintype.ofFinite _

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


def actualRectAxisDifference432 (n:ℕ)(a b:ActualStationaryRectPoint432 n)(i:Fin 4):ℤ:=
  ((b i).val:ℤ)-(a i).val

abbrev ActualRectAxisOccurrence432 (n:ℕ)(a b:ActualStationaryRectPoint432 n)(i:Fin 4):Type:=
  Fin (actualRectAxisDifference432 n a b i).natAbs

def actualRectAxisStoredIndex432 (n:ℕ)(a b:ActualStationaryRectPoint432 n)(i:Fin 4)
    (k:ActualRectAxisOccurrence432 n a b i):Fin n:=
  if h:actualRectAxisDifference432 n a b i<0 then
    ⟨(a i).val-1-k.val,by have ha:=(a i).isLt;omega⟩
  else
    ⟨(a i).val+k.val,by
      have hk:=k.isLt
      have hb:=(b i).isLt
      unfold actualRectAxisDifference432 at h hk
      have ht:(actualRectAxisDifference432 n a b i).natAbs=(b i).val-(a i).val:=by
        unfold actualRectAxisDifference432;omega
      change k.val<(actualRectAxisDifference432 n a b i).natAbs at hk
      omega⟩

def actualRectAxisStoredEdge432 (n:ℕ)(π:FrameOrder)(a b:ActualStationaryRectPoint432 n)(i:Fin 4)
    (k:ActualRectAxisOccurrence432 n a b i):ActualStationaryRectPoint432 n:=
  actualOrderedRectSegmentEdge432 n π i a b (actualRectAxisStoredIndex432 n a b i k)

def actualRectAxisSign432 (n:ℕ)(a b:ActualStationaryRectPoint432 n)(i:Fin 4):ℤ:=
  if actualRectAxisDifference432 n a b i<0 then -1 else 1

theorem actualRectAxisStoredIndexInjective432 (n:ℕ)(a b:ActualStationaryRectPoint432 n)(i:Fin 4):
    Function.Injective (actualRectAxisStoredIndex432 n a b i):=by
  intro k k' he
  have hval:=congrArg Fin.val he
  unfold actualRectAxisStoredIndex432 at hval
  by_cases h:actualRectAxisDifference432 n a b i<0
  · simp only [dif_pos h] at hval
    have hk:=k.isLt
    have hk':=k'.isLt
    have ht:(actualRectAxisDifference432 n a b i).natAbs=(a i).val-(b i).val:=by
      unfold actualRectAxisDifference432 at *
      omega
    apply Fin.ext
    omega
  · simp only [dif_neg h] at hval
    apply Fin.ext
    omega

theorem actualRectStoredEdgeInjective432 (n:ℕ)(π:FrameOrder)
    (a b:ActualStationaryRectPoint432 n)(i:Fin 4):
    Function.Injective (actualRectAxisStoredEdge432 n π a b i):=by
  intro k k' he
  have h:=congrFun he i
  simp [actualRectAxisStoredEdge432,actualOrderedRectSegmentEdge432] at h
  exact actualRectAxisStoredIndexInjective432 n a b i h

/-- Fixed physical lifted edge: actual path occurrence fiber
injects into the already counted constrained endpoint pairs. -/
def ActualRectStoredEdgeHit432 (n:ℕ)(π:FrameOrder)(i:Fin 4)(e:ActualStationaryRectPoint432 n):Type:=
  {q : (Σ ab:ActualStationaryRectPoint432 n×ActualStationaryRectPoint432 n,
      ActualRectAxisOccurrence432 n ab.1 ab.2 i)//
    actualRectAxisStoredEdge432 n π q.1.1 q.1.2 i q.2=e}

instance (n:ℕ)(π:FrameOrder)(i:Fin 4)(e:ActualStationaryRectPoint432 n):
    Fintype (ActualRectStoredEdgeHit432 n π i e):=by
  unfold ActualRectStoredEdgeHit432
  exact Fintype.ofFinite _

def actualRectStoredEdgeHitEmbedding432 (n:ℕ)(π:FrameOrder)(i:Fin 4)(e:ActualStationaryRectPoint432 n):
    ActualRectStoredEdgeHit432 n π i e↪ActualStationaryPairTransverseFiber432 n π i e where
  toFun q:=⟨q.val.1,by
    have ht:=actualOrderedRectSegmentEdgeTransverse432 n π i q.val.1.1 q.val.1.2
      (actualRectAxisStoredIndex432 n q.val.1.1 q.val.1.2 i q.val.2)
    exact (congrArg (fun ee=>ActualStationaryPairTransverse432 n π i ee q.val.1) q.property) ▸ ht⟩
  inj':=by
    intro q q' he
    apply Subtype.ext
    have hp:q.val.1=q'.val.1:=congrArg Subtype.val he
    rcases q with ⟨⟨ab,k⟩,hk⟩
    rcases q' with ⟨⟨ab',k'⟩,hk'⟩
    dsimp at hp
    subst ab'
    have h:k=k':=actualRectStoredEdgeInjective432 n π ab.1 ab.2 i (hk.trans hk'.symm)
    subst k'
    rfl

theorem actualRectStoredEdgeHitCount432 (n:ℕ)(π:FrameOrder)(i:Fin 4)(e:ActualStationaryRectPoint432 n):
    Fintype.card (ActualRectStoredEdgeHit432 n π i e)≤n^5:=by
  exact (Fintype.card_le_of_injective (actualRectStoredEdgeHitEmbedding432 n π i e)
    (actualRectStoredEdgeHitEmbedding432 n π i e).injective).trans
      (actualStationaryPairTransverseCount432 n π i e)

end Step17Source.Occupied.Marked.NativeRectOccurrence
#print axioms Step17Source.Occupied.Marked.NativeRectOccurrence.actualStationaryPairTransverseCount432
#print axioms Step17Source.Occupied.Marked.NativeRectOccurrence.actualRectStoredEdgeHitCount432
