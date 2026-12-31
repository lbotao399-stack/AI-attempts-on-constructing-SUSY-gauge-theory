import ActualOrdinaryPhysicalPathOccurrenceRead432

/-! Literal all-24 ordered rectangle pair read equals the true
finite labelled physical path occurrence sum on arbitrary fields.
This is the exact source rebind for X0 positive row/column prices. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {N:ℕ+}

def actualRectPhysicalOccurrenceRead432 (n R:ℕ)(π:FrameOrder)
    (a b:ActualStationaryRectPoint432 n)(i:Fin 4)
    (k:ActualRectAxisOccurrence432 n a b i)(root:Paper.Lattice N)
    (A:actualPhysicalComplexPotential432 N)(c:Fin 3):ℂ:=
  (actualRectAxisSign432 n a b i:ℂ)*
    A ((actualOrdinaryPeriodicLift root
      (actualRectRelativeLift432 n R (actualRectAxisStoredEdge432 n π a b i k)),i),c)

theorem actualRectStoredLiftFromPrefix432 (n R:ℕ)(π:FrameOrder)
    (a b:ActualStationaryRectPoint432 n)(i:Fin 4)(k:ActualRectAxisOccurrence432 n a b i):
    actualRectRelativeLift432 n R (actualRectAxisStoredEdge432 n π a b i k)=
      actualRectRelativeLift432 n R (actualRectPrefixPoint432 n π a b i)+
        Pi.single i (if actualRectAxisDifference432 n a b i<0 then -((k.val:ℤ)+1) else k.val):=by
  funext j
  by_cases hj:j=i
  · subst j
    unfold actualRectRelativeLift432 actualRectAxisStoredEdge432 actualRectPrefixPoint432
      actualOrderedRectSegmentEdge432
    simp only [if_pos rfl,Pi.add_apply,Pi.single_eq_same]
    rw [actualRectStoredAxisCoord432]
    ring
  · simp [actualRectRelativeLift432,actualRectAxisStoredEdge432,actualRectPrefixPoint432,
      actualOrderedRectSegmentEdge432,Pi.single_apply,hj,Pi.add_apply]

theorem actualRectAxisOccurrencePhysicalRead432 (n R:ℕ)(π:FrameOrder)
    (a b:ActualStationaryRectPoint432 n)(i:Fin 4)(root:Paper.Lattice N)
    (A:actualPhysicalComplexPotential432 N)(c:Fin 3):
    actualComplexPhysicalPathRead432 A c
      (actualOrdinaryPeriodicLift root (actualRectRelativeLift432 n R (actualRectPrefixPoint432 n π a b i)))
      (axisRoute i (actualRectAxisDifference432 n a b i))=
      ∑k:ActualRectAxisOccurrence432 n a b i,actualRectPhysicalOccurrenceRead432 n R π a b i k root A c:=by
  rw [actualComplexAxisRead432]
  unfold actualRectPhysicalOccurrenceRead432 actualRectAxisSign432
  by_cases h:actualRectAxisDifference432 n a b i<0
  · simp only [h,if_true,Int.cast_neg,Int.cast_one,neg_one_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [actualPhysicalLiftAdd432,actualRectStoredLiftFromPrefix432]
    simp only [h,if_true]
  · simp only [h,if_false,Int.cast_one,one_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [actualPhysicalLiftAdd432,actualRectStoredLiftFromPrefix432]
    simp only [h,if_false]

theorem actualRectPrefixFirst432 (n R:ℕ)(π:FrameOrder)(a b:ActualStationaryRectPoint432 n):
    actualRectPrefixPoint432 n π a b (π 0)=a:=by
  funext j
  unfold actualRectPrefixPoint432 actualOrderedRectSegmentEdge432
  simp [Equiv.symm_apply_apply]

theorem actualRectPrefixAdvance432 (n R:ℕ)(π:FrameOrder)
    (a b:ActualStationaryRectPoint432 n)(t:Fin 3):
    actualRectRelativeLift432 n R (actualRectPrefixPoint432 n π a b (π t.succ))=
      actualRectRelativeLift432 n R (actualRectPrefixPoint432 n π a b (π t.castSucc))+
        Pi.single (π t.castSucc) (actualRectAxisDifference432 n a b (π t.castSucc)):=by
  funext j
  have h1:(π.symm j).val<(t.castSucc:Fin 4).val ↔
      (π.symm j).val<(t.succ:Fin 4).val ∧ π.symm j≠t.castSucc:=by omega
  have h2:(j=π t.castSucc)↔π.symm j=t.castSucc:=by
    constructor
    · intro h; rw [h,Equiv.symm_apply_apply]
    · intro h; rw [←h,Equiv.apply_symm_apply]
  have h3:(j=π t.succ)↔π.symm j=t.succ:=by
    constructor
    · intro h; rw [h,Equiv.symm_apply_apply]
    · intro h; rw [←h,Equiv.apply_symm_apply]
  unfold actualRectRelativeLift432 actualRectPrefixPoint432 actualOrderedRectSegmentEdge432
    actualRectAxisDifference432
  simp only [Equiv.symm_apply_apply,Pi.add_apply,Pi.single_apply,h2,h3]
  by_cases ha:π.symm j=t.castSucc
  · have hb:π.symm j≠t.succ:=by rw [ha];intro h; have hv:=congrArg Fin.val h;omega
    have ht:π.symm j<t.succ:=by rw [ha]; exact Fin.castSucc_lt_succ t
    simp [ha,hb,ht]
    have hj:j=π t.castSucc:=h2.mpr ha
    rw [hj]
    ring
  · simp only [ha,if_false]
    by_cases hb:π.symm j=t.succ
    · simp [hb]
      have hn:¬t.succ<t.castSucc:=by omega
      simp [hn]
    · simp only [hb,if_false]
      have ht:π.symm j<t.succ↔π.symm j<t.castSucc:=by omega
      rw [ht]

theorem actualRectPairOccurrencePhysicalRead432 (n R:ℕ)(π:FrameOrder)
    (a b:ActualStationaryRectPoint432 n)(root:Paper.Lattice N)
    (A:actualPhysicalComplexPotential432 N)(c:Fin 3):
    actualComplexPhysicalPathRead432 A c (actualOrdinaryPeriodicLift root (actualRectRelativeLift432 n R a))
      (actualOrderedLiftRoute π (actualRectRelativeLift432 n R b-actualRectRelativeLift432 n R a))=
      ∑t:Fin 4,∑k:ActualRectAxisOccurrence432 n a b (π t),
        actualRectPhysicalOccurrenceRead432 n R π a b (π t) k root A c:=by
  have hd:actualRectRelativeLift432 n R b-actualRectRelativeLift432 n R a=
      fun i=>actualRectAxisDifference432 n a b i:=by
    funext i
    unfold actualRectRelativeLift432 actualRectAxisDifference432
    simp
    ring
  simp_rw [←actualRectAxisOccurrencePhysicalRead432]
  rw [hd]
  unfold actualOrderedLiftRoute
  simp_rw [actualComplexPhysicalPathReadAppend432,actualPhysicalAxisEnd432,actualPhysicalLiftAdd432]
  rw [←actualRectPrefixFirst432 n R π a b]
  have h1:=actualRectPrefixAdvance432 n R π a b (0:Fin 3)
  have h2:=actualRectPrefixAdvance432 n R π a b (1:Fin 3)
  have h3:=actualRectPrefixAdvance432 n R π a b (2:Fin 3)
  simp only [Fin.succ,Fin.castSucc] at h1 h2 h3
  rw [←h1,←h2,←h3]
  simp [Fin.sum_univ_four,add_assoc]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualRectPairOccurrencePhysicalRead432
