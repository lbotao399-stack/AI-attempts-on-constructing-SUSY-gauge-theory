import SignedRows.Occurrence

/-! On inserting an absent occurrence the exterior sign has norm one. Deleting it from that image gives back the same basis vector. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open ActualWickOrderedRecords851 ActualCanonicalOpenWord851 ActualExteriorCoefficientRead851
open scoped ComplexConjugate
variable {S : Type} [LinearOrder S]
local notation "V" => S →₀ ℂ
local notation "Ext" => ExteriorAlgebra ℂ (S →₀ ℂ)
local notation "Q0" => (0 : QuadraticForm ℂ (S →₀ ℂ))

theorem insert_some (i : S) (w : List S) (h : i ∉ w) :
    ∃ z t, insertOpen i w = some (z,t) := by
  induction w with
  | nil => exact ⟨_,_,rfl⟩
  | cons j w ih =>
    have h' : i ≠ j ∧ i ∉ w := by simpa using h
    rw [insertOpen, if_neg h'.1]
    split
    · exact ⟨_,_,rfl⟩
    · obtain ⟨z,t,eq⟩ := ih h'.2
      rw [eq]
      exact ⟨_,_,rfl⟩

theorem insertion (i : S) (u : Finset S) (h : i ∉ u) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ create i (actualOutputBasis u) = z • actualOutputBasis (insert i u) := by
  let w := u.sort (· ≤ ·)
  obtain ⟨z,t,eq⟩ := insert_some i w (by simpa [w] using h)
  obtain ⟨hz,pt⟩ := actualInsertOpenData i w z t eq
  have sort := actualInsertOpenSorted i w z t u.sortedLT_sort.pairwise eq
  have set : t.toFinset = insert i u := by
    ext j
    rw [List.mem_toFinset, pt.mem_iff]
    simp [w]
  refine ⟨z,hz,?_⟩
  rw [sorted_word u, ← set, actualSortedOpenBasis t sort]
  have e := actualInsertOpenExact (signedBasis S) i w
  rw [eq, evalOpen] at e
  exact e.symm

theorem occupied (i : S) (u : Finset S) (h : i ∈ u) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ create i (actualOutputBasis (u.erase i)) = z • actualOutputBasis u ∧
        z • eraseAt i (actualOutputBasis u) = actualOutputBasis (u.erase i) ∧
        create i (actualOutputBasis u) = 0 := by
  obtain ⟨z,hz,e⟩ := insertion i (u.erase i) (Finset.notMem_erase _ _)
  rw [Finset.insert_erase h] at e
  refine ⟨z,hz,e,?_,?_⟩
  · rw [← map_smul, ← e, erase_create, if_pos rfl, one_smul,
      erase_missing i _ (Finset.notMem_erase _ _)]
    simp [create]
  · have eq := create_twice i (actualOutputBasis (u.erase i))
    rw [e] at eq
    have hn : z ≠ 0 := by intro hn; simp [hn] at hz
    unfold create at eq ⊢
    rw [mul_smul_comm] at eq
    exact (smul_eq_zero.mp eq).resolve_left hn

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.insert_some
#print axioms XuGap.SignedRows.insertion
#print axioms XuGap.SignedRows.occupied
