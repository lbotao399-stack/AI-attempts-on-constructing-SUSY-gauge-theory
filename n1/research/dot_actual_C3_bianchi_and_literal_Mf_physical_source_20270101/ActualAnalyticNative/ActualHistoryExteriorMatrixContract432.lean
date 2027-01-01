import ActualHistoryTensorDoubleLift432

/-! Actual finite matrix contraction reindex. The selected
inserted axis uniquely determines the corresponding sorted face;
no brute expansion over all pairs of subsets. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualHistExteriorMatrixContract432 (r:ℕ)(p:HistMomentum)
    (J:HistFace r)(f:HistFace (r+1)→ℂ)(u:Finset (Fin 4)→ℂ)
    (hu:∀I,f I=u I.val):
    ∑I:HistFace (r+1),histDnext r p I J*f I =
      histExteriorContract 1 4 (fun _ I=>u I) p J.val:=by
  classical
  unfold histDnext histExteriorContract
  simp_rw [Finset.sum_mul]
  have hrow (I:HistFace (r+1)):
      (∑a∈I.val,(if I.val.erase a=J.val then
          (-1:ℂ)^((I.val.filter (fun b=>b<a)).card)*histQ p a else 0)*f I)=
        ∑a:Fin 4,(if a∈I.val ∧ I.val.erase a=J.val then
          (-1:ℂ)^((I.val.filter (fun b=>b<a)).card)*histQ p a else 0)*f I:=by
    calc
      _=∑a∈I.val,(if a∈I.val ∧ I.val.erase a=J.val then
          (-1:ℂ)^((I.val.filter (fun b=>b<a)).card)*histQ p a else 0)*f I:=by
        apply Finset.sum_congr rfl
        intro a ha
        simp [ha]
      _=_:=by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro a _ ha
        simp [ha]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha:a∈J.val
  · have hbad:∀I:HistFace (r+1),¬(a∈I.val ∧ I.val.erase a=J.val):=by
      intro I h
      have hh:a∈I.val.erase a:=h.2.symm ▸ ha
      simpa using hh
    simp [hbad,ha]
  · let I0:HistFace (r+1):=⟨insert a J.val,by rw [Finset.card_insert_of_notMem ha,J.property]⟩
    have hI0:a∈I0.val ∧ I0.val.erase a=J.val:=by
      simp [I0,Finset.erase_insert ha]
    have hUnique (I:HistFace (r+1))(hi:I≠I0):¬(a∈I.val ∧ I.val.erase a=J.val):=by
      intro hh
      apply hi
      apply Subtype.ext
      change I.val=insert a J.val
      rw [←hh.2,Finset.insert_erase hh.1]
    rw [Finset.sum_eq_single I0]
    · have hfilter:(I0.val.filter (fun b=>b<a))=J.val.filter (fun b=>b<a):=by
        ext b
        simp only [I0,Finset.mem_filter,Finset.mem_insert]
        constructor
        · rintro ⟨rfl|hb,hlt⟩
          · exact (lt_irrefl _ hlt).elim
          · exact ⟨hb,hlt⟩
        · rintro ⟨hb,hlt⟩
          exact ⟨Or.inr hb,hlt⟩
      simp [hI0,hfilter,ha,histQ,hu,I0]
    · intro I _ hi
      simp [hUnique I hi]
    · simp

/-- Analytic sharp is contraction at the true negative momentum. -/
theorem actualHistExteriorMatrixContractSharp432 (r:ℕ)(p:HistMomentum)
    (J:HistFace r)(f:HistFace (r+1)→ℂ)(u:Finset (Fin 4)→ℂ)
    (hu:∀I,f I=u I.val):
    ∑I:HistFace (r+1),histDnextStar r p J I*f I =
      histExteriorContract (-1) 4 (fun _ I=>u I) p J.val:=by
  rw [show (∑I:HistFace (r+1),histDnextStar r p J I*f I) =
    ∑I:HistFace (r+1),histDnext r (-p) I J*f I by rfl,
    actualHistExteriorMatrixContract432 r (-p) J f u hu]
  simp [histExteriorContract,Pi.neg_apply] <;> ring_nf

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistExteriorMatrixContract432
