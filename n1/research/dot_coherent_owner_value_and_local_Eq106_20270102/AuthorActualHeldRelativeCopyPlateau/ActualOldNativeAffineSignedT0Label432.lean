import ActualOldNativeLiteralT0Tags432
import ActualOldNativeSignedAffineCoordinates432

/-! Literal signed spatial permutation of the full centered T0 labels and
ordered J-fold box draws. This is geometry only, not a signed Q law. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 300000

def actualOldNativeAffineSignedLift432 (h:ActualOldNativeAffineChannel432)
    (z:LiftVector):LiftVector :=
  fun j=>if h.2 (h.1.symm j) then z (h.1.symm j) else -z (h.1.symm j)

def actualOldNativeFinComplement432 {m:ℕ}(i:Fin m):Fin m :=
  ⟨m-1-i.val,by have hi:=i.isLt; omega⟩

theorem actualOldNativeFinComplementInvolutive432 (m:ℕ):
    Function.Involutive (@actualOldNativeFinComplement432 m) := by
  intro i
  apply Fin.ext
  have hi:=i.isLt
  simp only [actualOldNativeFinComplement432]
  omega

def actualOldNativeAffineSignedDigit432 (m:ℕ)(h:ActualOldNativeAffineChannel432):
    (Fin 4→Fin m) ≃ (Fin 4→Fin m) where
  toFun d j:=if h.2 (h.1.symm j) then d (h.1.symm j)
      else actualOldNativeFinComplement432 (d (h.1.symm j))
  invFun d i:=if h.2 i then d (h.1 i) else actualOldNativeFinComplement432 (d (h.1 i))
  left_inv d:=by
    funext i
    dsimp
    rw [Equiv.symm_apply_apply]
    cases hh:h.2 i <;> simp [hh]
    exact actualOldNativeFinComplementInvolutive432 m (d i)
  right_inv d:=by
    funext j
    dsimp
    rw [Equiv.apply_symm_apply]
    cases hh:h.2 (h.1.symm j) <;> simp [hh]
    exact actualOldNativeFinComplementInvolutive432 m (d j)

def actualOldNativeAffineSignedT0Label432 (L J:ℕ)(h:ActualOldNativeAffineChannel432):
    ActualOldNativeT0Label432 L J ≃ ActualOldNativeT0Label432 L J :=
  actualOldNativeAffineSignedDigit432 _ h

theorem actualOldNativeAffineSignedT0LabelLift432 (L J:ℕ)(h:ActualOldNativeAffineChannel432)
    (u:ActualOldNativeT0Label432 L J):
    actualOldNativeT0Lift432 L J (actualOldNativeAffineSignedT0Label432 L J h u)=
      actualOldNativeAffineSignedLift432 h (actualOldNativeT0Lift432 L J u):=by
  funext j
  unfold actualOldNativeT0Lift432 actualOldNativeAffineSignedLift432
    actualOldNativeAffineSignedT0Label432 actualOldNativeAffineSignedDigit432
  dsimp
  cases hh:h.2 (h.1.symm j)
  · simp only [hh,Bool.false_eq_true,if_false,actualOldNativeFinComplement432]
    have hi:=(u (h.1.symm j)).isLt
    omega
  · simp [hh]

def actualOldNativeAffineSignedT0Draw432 (L J:ℕ)(h:ActualOldNativeAffineChannel432):
    ActualFirstVariableOffsetChoice L J ≃ ActualFirstVariableOffsetChoice L J where
  toFun d t:=actualOldNativeAffineSignedDigit432 L h (d t)
  invFun d t:=(actualOldNativeAffineSignedDigit432 L h).symm (d t)
  left_inv d:=by funext t; exact Equiv.symm_apply_apply _ _
  right_inv d:=by funext t; exact Equiv.apply_symm_apply _ _

theorem actualOldNativeAffineSignedT0DrawOffset432 (L J:ℕ)(hOdd:L%2=1)
    (h:ActualOldNativeAffineChannel432)(d:ActualFirstVariableOffsetChoice L J):
    actualFirstVariableOffset L J (actualOldNativeAffineSignedT0Draw432 L J h d)=
      actualOldNativeAffineSignedLift432 h (actualFirstVariableOffset L J d):=by
  funext j
  unfold actualFirstVariableOffset actualOldNativeAffineSignedLift432
  cases hh:h.2 (h.1.symm j)
  · simp only [hh,Bool.false_eq_true,if_false,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    simp only [actualOldNativeAffineSignedT0Draw432,actualOldNativeAffineSignedDigit432,
      Equiv.coe_fn_mk,hh,Bool.false_eq_true,if_false,actualOldNativeFinComplement432]
    have hi:=(d t (h.1.symm j)).isLt
    omega
  · simp [actualOldNativeAffineSignedT0Draw432,actualOldNativeAffineSignedDigit432,hh]

theorem actualOldNativeAffineSignedT0Member432 (L J:ℕ)(hOdd:L%2=1)
    (h:ActualOldNativeAffineChannel432)(d:ActualFirstVariableOffsetChoice L J):
    actualOldNativeT0Member432 L J (actualOldNativeAffineSignedT0Draw432 L J h d)=
      actualOldNativeAffineSignedT0Label432 L J h (actualOldNativeT0Member432 L J d):=by
  apply actualOldNativeT0LiftInjective432
  rw [actualOldNativeT0MemberLift432,actualOldNativeAffineSignedT0LabelLift432,
    actualOldNativeT0MemberLift432,actualOldNativeAffineSignedT0DrawOffset432 L J hOdd]

theorem actualOldNativeAffineSignedT0Root432(L J:ℕ)(h:ActualOldNativeAffineChannel432):
    actualOldNativeAffineSignedT0Label432 L J h (actualOldNativeT0Root432 L J)=
      actualOldNativeT0Root432 L J:=by
  apply actualOldNativeT0LiftInjective432
  rw [actualOldNativeAffineSignedT0LabelLift432,actualOldNativeT0RootLift432]
  funext j
  simp [actualOldNativeAffineSignedLift432]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedT0LabelLift432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedT0DrawOffset432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedT0Member432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedT0Root432
