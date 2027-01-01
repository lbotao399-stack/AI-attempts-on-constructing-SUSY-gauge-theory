import ActualOrdinaryRegularDualColumnSymbol432

/-! Literal 4D signed face differential d2 d1=0 on the actual
HistFace indices. The finite exterior index normalization is
explicit; only scalar commutativity is used. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def actualHistFace01_432:HistFace 2:=⟨{0,1},by decide⟩
def actualHistFace02_432:HistFace 2:=⟨{0,2},by decide⟩
def actualHistFace03_432:HistFace 2:=⟨{0,3},by decide⟩
def actualHistFace12_432:HistFace 2:=⟨{1,2},by decide⟩
def actualHistFace13_432:HistFace 2:=⟨{1,3},by decide⟩
def actualHistFace23_432:HistFace 2:=⟨{2,3},by decide⟩

theorem actualHistTwoUniv432:
    (Finset.univ:Finset (HistFace 2))=
      {actualHistFace01_432,actualHistFace02_432,actualHistFace03_432,
       actualHistFace12_432,actualHistFace13_432,actualHistFace23_432}:=by decide

def actualHistFace012_432:HistFace 3:=⟨{0,1,2},by decide⟩
def actualHistFace013_432:HistFace 3:=⟨{0,1,3},by decide⟩
def actualHistFace023_432:HistFace 3:=⟨{0,2,3},by decide⟩
def actualHistFace123_432:HistFace 3:=⟨{1,2,3},by decide⟩

theorem actualHistThreeCases432 (I:HistFace 3):
    I=actualHistFace012_432 ∨ I=actualHistFace013_432 ∨
      I=actualHistFace023_432 ∨ I=actualHistFace123_432:=by
  revert I
  decide

theorem actualHistD2D1Zero432 (p:HistMomentum):
    histDnext 2 p*histD1 p=0:=by
  ext I j
  rcases actualHistThreeCases432 I with rfl|rfl|rfl|rfl <;>
    fin_cases j <;>
    simp [Matrix.mul_apply,actualHistTwoUniv432,histDnext,histD1,
      actualHistFace01_432,actualHistFace02_432,actualHistFace03_432,
      actualHistFace12_432,actualHistFace13_432,actualHistFace23_432,
      actualHistFace012_432,actualHistFace013_432,actualHistFace023_432,actualHistFace123_432,
      Finset.sum_insert,Finset.sum_singleton,Finset.filter_insert] <;> ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistD2D1Zero432
