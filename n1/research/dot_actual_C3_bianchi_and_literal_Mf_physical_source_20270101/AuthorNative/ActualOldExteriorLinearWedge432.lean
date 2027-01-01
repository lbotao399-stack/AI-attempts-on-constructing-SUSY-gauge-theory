import ActualOldThreeFormHarmonicDirection432

/-! Actual harmonic linearized exterior matrix and top-form constraint. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def actualOldExteriorLinearWedge432 (r:ℕ)(v:Fin 4→ℂ):
    Matrix (HistFace (r+1)) (HistFace r) ℂ :=
  fun I J=>∑a∈I.val,if I.val.erase a=J.val then
      (-1:ℂ)^((I.val.filter fun b=>b<a).card)*v a else 0

theorem actualOldExteriorLinearWedgeAtQ432 (r:ℕ)(p:HistMomentum):
    actualOldExteriorLinearWedge432 r (histQ p)=histDnext r p:=rfl

theorem actualOldPhysicalTopFace432 (I:HistFace 4):I.val=Finset.univ:=by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp [I.property]

def actualOldThreeFormMissing432 (i:Fin 4):HistFace 3:=
  ⟨Finset.univ.erase i,by simp⟩

theorem actualOldThreeFormMissingSign432 (i:Fin 4):
    ((Finset.univ:Finset (Fin 4)).filter (fun b => b < i)).card = i.val := by
  fin_cases i <;> decide

theorem actualOldExteriorTopWedgeRead432 (v:Fin 4→ℂ)(z:HistFace 3→ℂ)
    (I:HistFace 4):
    (actualOldExteriorLinearWedge432 3 v).mulVec z I=
      ∑i,v i*actualOldThreeFormDual432 z i:=by
  classical
  unfold Matrix.mulVec dotProduct actualOldExteriorLinearWedge432
  simp only [actualOldPhysicalTopFace432 I,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (actualOldThreeFormMissing432 i)]
  · simp only [actualOldThreeFormMissing432,actualOldThreeFormDual432,if_true,actualOldThreeFormMissingSign432]
    ring_nf
    rfl
  · intro J _ hJ
    have h:(Finset.univ.erase i:Finset (Fin 4))≠J.val:=by
      intro hh
      apply hJ
      exact Subtype.ext hh.symm
    simp [h]
  · simp

theorem actualOldThreeFormRealClosedDirection432 (z:HistFace 3→ℂ):
    ∃ n:Fin 4→ℝ,n≠0 ∧
      (actualOldExteriorLinearWedge432 3 (fun i=>(n i:ℂ))).mulVec z=0:=by
  obtain ⟨n,hn,hz⟩:=actualOldThreeFormRealDirection432 z
  refine ⟨n,hn,?_⟩
  funext I
  exact (actualOldExteriorTopWedgeRead432 (fun i=>(n i:ℂ)) z I).trans hz

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldThreeFormRealClosedDirection432
