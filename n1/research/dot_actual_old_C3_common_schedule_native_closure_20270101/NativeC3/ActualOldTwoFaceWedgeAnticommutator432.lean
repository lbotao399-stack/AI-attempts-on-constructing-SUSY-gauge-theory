import ActualOldExteriorWedgeAnticommutator432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
set_option maxHeartbeats 5000000 in
theorem actualOldTwoFaceCoeffAnticommutator432
    (I K:HistFace 2)(a b:Fin 4):
    (∑J:HistFace 1,actualOldExteriorWedgeCoeff432 1 I J b*actualOldExteriorWedgeCoeff432 1 K J a)+
      (∑U:HistFace 3,actualOldExteriorWedgeCoeff432 2 U I a*actualOldExteriorWedgeCoeff432 2 U K b)=
      if a=b ∧ I=K then 1 else 0:=by
  revert I K a b
  decide

theorem actualOldTwoFaceWedgeAnticommutator432 (n:Fin 4→ℂ)(a:Fin 4):
    actualOldExteriorLinearWedge432 1 n*actualOldExteriorInsertionTranspose432 1 a+
      actualOldExteriorInsertionTranspose432 2 a*actualOldExteriorLinearWedge432 2 n=
      n a • (1:Matrix (HistFace 2) (HistFace 2) ℂ):=by
  classical
  ext I K
  simp only [Matrix.add_apply,Matrix.mul_apply,actualOldExteriorInsertionTranspose432,
    actualOldExteriorWedgeCoeffRead432,Finset.sum_mul,Finset.mul_sum,Matrix.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm (s:=(Finset.univ:Finset (HistFace 1))) (t:=(Finset.univ:Finset (Fin 4))),
      Finset.sum_comm (s:=(Finset.univ:Finset (HistFace 3))) (t:=(Finset.univ:Finset (Fin 4)))]
  rw [←Finset.sum_add_distrib]
  calc
    _=∑b:Fin 4, ((∑J:HistFace 1,(actualOldExteriorWedgeCoeff432 1 I J b:ℂ)*
        (actualOldExteriorWedgeCoeff432 1 K J a:ℂ))+
      (∑U:HistFace 3,(actualOldExteriorWedgeCoeff432 2 U I a:ℂ)*
        (actualOldExteriorWedgeCoeff432 2 U K b:ℂ)))*n b:=by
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
      have h:=congrArg (fun x:ℤ=>(x:ℂ)) (actualOldTwoFaceCoeffAnticommutator432 I K a b)
      push_cast at h
      rw [h]
    _=n a * (1:Matrix (HistFace 2) (HistFace 2) ℂ) I K:=by
      rw [Finset.sum_eq_single a]
      · by_cases h:I=K <;> simp [Matrix.one_apply,h]
      · intro b _ hb
        simp [Ne.symm hb]
      · simp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldTwoFaceWedgeAnticommutator432
