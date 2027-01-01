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

/-- A signed insertion coefficient is integral and completely finite.
This avoids normalizing complex Finset products by brute simp. -/
def actualHistD1Coeff432 (I:HistFace 2)(j a:Fin 4):ℤ:=
  if a∈I.val ∧ I.val.erase a={j} then
    (-1:ℤ)^((I.val.filter (fun b=>b<a)).card) else 0

def actualHistD2Coeff432 (I:HistFace 3)(J:HistFace 2)(a:Fin 4):ℤ:=
  if a∈I.val ∧ I.val.erase a=J.val then
    (-1:ℤ)^((I.val.filter (fun b=>b<a)).card) else 0

theorem actualHistD1CoeffRead432 (p:HistMomentum)(I:HistFace 2)(j:Fin 4):
    histD1 p I j=∑a:Fin 4,(actualHistD1Coeff432 I j a:ℂ)*histQ p a:=by
  classical
  unfold histD1
  calc
    _ = ∑a∈I.val,(actualHistD1Coeff432 I j a:ℂ)*histQ p a:=by
      apply Finset.sum_congr rfl
      intro a ha
      by_cases h:I.val.erase a={j} <;> simp [actualHistD1Coeff432,ha,h]
    _ = _:=by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      simp [actualHistD1Coeff432,ha]

theorem actualHistD2CoeffRead432 (p:HistMomentum)(I:HistFace 3)(J:HistFace 2):
    histDnext 2 p I J=∑a:Fin 4,(actualHistD2Coeff432 I J a:ℂ)*histQ p a:=by
  classical
  unfold histDnext
  calc
    _ = ∑a∈I.val,(actualHistD2Coeff432 I J a:ℂ)*histQ p a:=by
      apply Finset.sum_congr rfl
      intro a ha
      by_cases h:I.val.erase a=J.val <;> simp [actualHistD2Coeff432,ha,h]
    _ = _:=by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      simp [actualHistD2Coeff432,ha]

def actualHistD2D1Coeff432 (I:HistFace 3)(j a b:Fin 4):ℤ:=
  ∑J:HistFace 2,actualHistD2Coeff432 I J a*actualHistD1Coeff432 J j b

theorem actualHistD2D1CoeffAntisym432 (I:HistFace 3)(j a b:Fin 4):
    actualHistD2D1Coeff432 I j a b= -actualHistD2D1Coeff432 I j b a:=by
  revert I j a b
  decide

theorem actualHistD2D1Zero432 (p:HistMomentum):
    histDnext 2 p*histD1 p=0:=by
  classical
  ext I j
  simp only [Matrix.mul_apply,Matrix.zero_apply,actualHistD1CoeffRead432,actualHistD2CoeffRead432,
    Finset.sum_mul,Finset.mul_sum]
  have hsum:(∑J:HistFace 2,∑a:Fin 4,∑b:Fin 4,
      (actualHistD2Coeff432 I J a:ℂ)*histQ p a*
      ((actualHistD1Coeff432 J j b:ℂ)*histQ p b)) =
      ∑a:Fin 4,∑b:Fin 4,(actualHistD2D1Coeff432 I j a b:ℂ)*histQ p a*histQ p b:=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    simp only [actualHistD2D1Coeff432,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro J _
    ring
  have hswap:(∑J:HistFace 2,∑b:Fin 4,∑a:Fin 4,
      (actualHistD2Coeff432 I J a:ℂ)*histQ p a*
      ((actualHistD1Coeff432 J j b:ℂ)*histQ p b)) =
      ∑J:HistFace 2,∑a:Fin 4,∑b:Fin 4,
      (actualHistD2Coeff432 I J a:ℂ)*histQ p a*
      ((actualHistD1Coeff432 J j b:ℂ)*histQ p b):=by
    apply Finset.sum_congr rfl
    intro J _
    rw [Finset.sum_comm]
  rw [hswap,hsum]
  let z:ℂ:=∑a:Fin 4,∑b:Fin 4,(actualHistD2D1Coeff432 I j a b:ℂ)*histQ p a*histQ p b
  change z=0
  have hz:z= -z:=by
    unfold z
    calc
      _ = ∑a:Fin 4,∑b:Fin 4,(actualHistD2D1Coeff432 I j b a:ℂ)*histQ p b*histQ p a :=
        Finset.sum_comm
      _ = ∑a:Fin 4,∑b:Fin 4,-((actualHistD2D1Coeff432 I j a b:ℂ)*histQ p a*histQ p b):=by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        rw [actualHistD2D1CoeffAntisym432 I j b a,Int.cast_neg]
        ring
      _ = _ := by simp only [Finset.sum_neg_distrib]
  linear_combination (1 / 2 : ℂ) * hz

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistD2D1Zero432
