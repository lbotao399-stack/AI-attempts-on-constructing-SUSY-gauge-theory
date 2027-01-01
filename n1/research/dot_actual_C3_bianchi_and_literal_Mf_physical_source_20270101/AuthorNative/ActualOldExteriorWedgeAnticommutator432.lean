import ActualOldExteriorWedgeRead432
import Mathlib.Tactic

/-! Integer coefficient anticommutator of the actual sorted physical exterior
wedge and its same-axis insertion transpose.  All four-dimensional finite
coefficient signs are checked before introducing arbitrary complex n. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def actualOldExteriorWedgeCoeff432 (r:ℕ)(I:HistFace (r+1))(J:HistFace r)(b:Fin 4):ℤ:=
  if b∈I.val ∧ I.val.erase b=J.val then
    (-1:ℤ)^((I.val.filter (fun x=>x<b)).card) else 0

theorem actualOldExteriorWedgeCoeffRead432 (r:ℕ)(n:Fin 4→ℂ)
    (I:HistFace (r+1))(J:HistFace r):
    actualOldExteriorLinearWedge432 r n I J=
      ∑b:Fin 4,(actualOldExteriorWedgeCoeff432 r I J b:ℂ)*n b:=by
  classical
  unfold actualOldExteriorLinearWedge432
  calc
    _=∑b∈I.val,(actualOldExteriorWedgeCoeff432 r I J b:ℂ)*n b:=by
      apply Finset.sum_congr rfl
      intro b hb
      by_cases he:I.val.erase b=J.val <;> simp [actualOldExteriorWedgeCoeff432,hb,he]
    _=_:=by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb
      simp [actualOldExteriorWedgeCoeff432,hb]

def actualOldExteriorInsertionTranspose432 (r:ℕ)(a:Fin 4):
    Matrix (HistFace r) (HistFace (r+1)) ℂ:=
  fun J I=>(actualOldExteriorWedgeCoeff432 r I J a:ℂ)

set_option maxHeartbeats 1000000 in
theorem actualOldExteriorCoeffAnticommutator432
    (I K:HistFace 3)(a b:Fin 4):
    (∑J:HistFace 2,actualOldExteriorWedgeCoeff432 2 I J b*actualOldExteriorWedgeCoeff432 2 K J a)+
      (∑U:HistFace 4,actualOldExteriorWedgeCoeff432 3 U I a*actualOldExteriorWedgeCoeff432 3 U K b)=
      if a=b ∧ I=K then 1 else 0:=by
  revert I K a b
  decide

theorem actualOldExteriorWedgeAnticommutator432 (n:Fin 4→ℂ)(a:Fin 4):
    actualOldExteriorLinearWedge432 2 n*actualOldExteriorInsertionTranspose432 2 a+
      actualOldExteriorInsertionTranspose432 3 a*actualOldExteriorLinearWedge432 3 n=
      n a • (1:Matrix (HistFace 3) (HistFace 3) ℂ):=by
  classical
  ext I K
  simp only [Matrix.add_apply,Matrix.mul_apply,actualOldExteriorInsertionTranspose432,
    actualOldExteriorWedgeCoeffRead432,Finset.sum_mul,Finset.mul_sum,Matrix.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm (s:=(Finset.univ:Finset (HistFace 2))) (t:=(Finset.univ:Finset (Fin 4))),
      Finset.sum_comm (s:=(Finset.univ:Finset (HistFace 4))) (t:=(Finset.univ:Finset (Fin 4)))]
  rw [←Finset.sum_add_distrib]
  calc
    _=∑b:Fin 4, ((∑J:HistFace 2,(actualOldExteriorWedgeCoeff432 2 I J b:ℂ)*
        (actualOldExteriorWedgeCoeff432 2 K J a:ℂ))+
      (∑U:HistFace 4,(actualOldExteriorWedgeCoeff432 3 U I a:ℂ)*
        (actualOldExteriorWedgeCoeff432 3 U K b:ℂ)))*n b:=by
      apply Finset.sum_congr rfl
      intro b _
      simp only [add_mul,Finset.sum_mul]
      congr 1
      · apply Finset.sum_congr rfl
        intro J _
        ring
      · apply Finset.sum_congr rfl
        intro U _
        ring
    _=∑b:Fin 4,(if a=b ∧ I=K then 1 else 0:ℂ)*n b:=by
      apply Finset.sum_congr rfl
      intro b _
      have h:=congrArg (fun x:ℤ=>(x:ℂ)) (actualOldExteriorCoeffAnticommutator432 I K a b)
      push_cast at h
      rw [h]
    _=n a * (1:Matrix (HistFace 3) (HistFace 3) ℂ) I K:=by
      rw [Finset.sum_eq_single a]
      · by_cases h:I=K <;> simp [Matrix.one_apply,h]
      · intro b _ hb
        simp [Ne.symm hb]
      · simp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldExteriorCoeffAnticommutator432
#print axioms Step17Source.Occupied.HardTwo.actualOldExteriorWedgeAnticommutator432
