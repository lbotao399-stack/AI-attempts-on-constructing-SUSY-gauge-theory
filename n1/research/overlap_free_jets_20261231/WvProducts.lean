import WvLetters

/-!
# Every invariant free polynomial admits an unrestricted preimage of the same weight
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

theorem multiply_raw {m n : ℕ} {P Q : Raw} (h : P ∈ rawDim m) (g : Q ∈ rawDim n) :
    P * Q ∈ rawDim (m+n) := by
  have a := Submodule.mul_mem_mul h g
  rw [rawDim,rawDim,Submodule.span_mul_span] at a
  refine Submodule.span_mono ?_ a
  rintro _ ⟨_,⟨l,hl,wl,rfl⟩,_,⟨k,_,wk,rfl⟩,rfl⟩
  exact ⟨l ++ k,by simp [hl],by simpa [wordWeight] using Nat.add_le_add wl wk,
    (LatticeDag.Symmetry.word_append l k).symm⟩

theorem multiply_reached {m n : ℕ} {v w : Alg} (h : v ∈ reached m) (g : w ∈ reached n) :
    v * w ∈ reached (m+n) := by
  obtain ⟨P,hP,rfl⟩ := h
  obtain ⟨Q,hQ,rfl⟩ := g
  exact ⟨P*Q,multiply_raw hP hQ,map_mul symbol P Q⟩

theorem word_reached (l : List Name) (h : l ≠ []) (g : ∀ i ∈ l, i.Good) :
    FreeModel.word l ∈ reached (wt l) := by
  induction l with
  | nil => exact (h rfl).elim
  | cons i l ih =>
    have a := letter_reached i (g i List.mem_cons_self)
    by_cases e : l = []
    · simpa [e,FreeModel.word,wt] using a
    · exact multiply_reached a (ih e fun j hj => g j (List.mem_cons_of_mem i hj))

theorem unrestricted (n : ℕ) : Low n ≤ reached n := by
  refine le_trans inf_le_left (Submodule.span_le.mpr ?_)
  rintro _ ⟨l,⟨h,g,w⟩,rfl⟩
  exact Submodule.map_mono (rawDim_mono w) (word_reached l h g)

#print axioms LinearJets.multiply_raw
#print axioms LinearJets.multiply_reached
#print axioms LinearJets.word_reached
#print axioms LinearJets.unrestricted
end LinearJets
