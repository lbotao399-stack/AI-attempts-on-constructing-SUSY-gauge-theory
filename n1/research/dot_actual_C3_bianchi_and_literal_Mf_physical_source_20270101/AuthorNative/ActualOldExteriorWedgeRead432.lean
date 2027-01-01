import ActualOldExteriorLinearWedge432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def actualOldExteriorErase432 {r:ℕ}(I:HistFace (r+1))(a:↥I.val):HistFace r :=
  ⟨I.val.erase a.val,by
    rw [Finset.card_erase_of_mem a.property,I.property]
    omega⟩

def actualOldExteriorSign432 (I:Finset (Fin 4))(a:Fin 4):ℂ :=
  (-1:ℂ)^((I.filter (fun b=>b<a)).card)

theorem actualOldExteriorWedgeLinearRead432
    (r:ℕ)(n:Fin 4→ℂ)(u:HistFace r→ℂ)(I:HistFace (r+1)):
    (actualOldExteriorLinearWedge432 r n).mulVec u I=
      ∑a:I.val,actualOldExteriorSign432 I.val a.val*n a.val*
        u (actualOldExteriorErase432 I a):=by
  classical
  unfold Matrix.mulVec dotProduct actualOldExteriorLinearWedge432
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm,←Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (actualOldExteriorErase432 I a)]
  · simp [actualOldExteriorSign432,actualOldExteriorErase432]
  · intro J _ hJ
    have h:I.val.erase a.val≠J.val:=by
      intro hh
      exact hJ (Subtype.ext hh.symm)
    simp [h]
  · simp
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldExteriorWedgeLinearRead432
