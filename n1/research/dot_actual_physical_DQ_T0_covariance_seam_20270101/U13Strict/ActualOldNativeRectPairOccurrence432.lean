import ActualOldNativeRectPairTransverseCount432

/-! Exact actual ordered rectangle path occurrence roster:
one finite ordinal per stored link in each axial segment,
negative direction uses the actual lower predecessor, and
transverse coordinates at its true physical earlier/later end.
This is a pre-sum labelled polynomial, not an enlarged graph. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators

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
      have hk0:=Nat.lt_of_lt_of_eq hk ht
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
    have hk0:=Nat.lt_of_lt_of_eq hk ht
    have hk1:=Nat.lt_of_lt_of_eq hk' ht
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
    Fintype (ActualRectStoredEdgeHit432 n π i e):=by unfold ActualRectStoredEdgeHit432; exact Fintype.ofFinite _

def actualRectStoredEdgeHitEmbedding432 (n:ℕ)(π:FrameOrder)(i:Fin 4)(e:ActualStationaryRectPoint432 n):
    ActualRectStoredEdgeHit432 n π i e↪ActualStationaryPairTransverseFiber432 n π i e where
  toFun q:=⟨q.val.1,by
    have h:=actualOrderedRectSegmentEdgeTransverse432 n π i q.val.1.1 q.val.1.2
      (actualRectAxisStoredIndex432 n q.val.1.1 q.val.1.2 i q.val.2)
    change ActualStationaryPairTransverse432 n π i (actualRectAxisStoredEdge432 n π q.val.1.1 q.val.1.2 i q.val.2) q.val.1 at h
    simpa only [q.property] using h⟩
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

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualRectStoredEdgeHitCount432

