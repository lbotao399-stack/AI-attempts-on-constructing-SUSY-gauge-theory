import ActualOldNativePhysicalFlatPatchSquare432

/-! Literal geometry-only split of HistFace/HistTwo and actual
registered positive physical row labels from
ActualPhysicalRowMatrixRegistration432. The full numerical modules
must import these exact declarations instead of redeclaring. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
abbrev HistFace (r:ℕ):={I:Finset (Fin 4)//I.card=r}
abbrev HistTwo:=HistFace 2
abbrev RegisteredFace (n:ℕ):=Site n × HistTwo
def orderedFaceAxis (I:HistTwo)(j:Fin 2):Fin 4:=
  if j=0 then I.val.min' (by
    have h:=I.property
    exact Finset.card_pos.mp (by omega))
  else I.val.max' (by
    have h:=I.property
    exact Finset.card_pos.mp (by omega))

def actualOldPositivePairHistTwo432(j k:Fin 4)(h:j<k):HistTwo:=
  ⟨{j,k},Finset.card_pair (ne_of_lt h)⟩

theorem actualOldPositivePairHistTwoAxes432(j k:Fin 4)(h:j<k):
    orderedFaceAxis (actualOldPositivePairHistTwo432 j k h) 0=j ∧
    orderedFaceAxis (actualOldPositivePairHistTwo432 j k h) 1=k:=by
  constructor
  · simp [orderedFaceAxis,actualOldPositivePairHistTwo432,Finset.min'_pair,min_eq_left h.le]
  · simp [orderedFaceAxis,actualOldPositivePairHistTwo432,Finset.max'_pair,max_eq_right h.le,
      show (1:Fin 2)≠0 by decide]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldPositivePairHistTwoAxes432
