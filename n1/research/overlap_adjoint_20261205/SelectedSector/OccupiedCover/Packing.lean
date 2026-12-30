import OccupiedCover.SeparatedLevels

/-! A greedy packing in the connected union. Use the cardinal of the old ball list even when every ball and every path wraps. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open ActualNativeFaceSelectorBall851
variable {n : ℕ} [NeZero n] {x y z : Site n} {a b : ℕ}

theorem diameter {K s : Finset (Site n)} (hs : joins s) (cov : s ⊆ region b K)
    (hx : x ∈ s) (hy : y ∈ s) :
    nativeSupDist x y < K.card * (2*b+1) := by
  by_contra! d
  have h : ∀ i < K.card+1, i*(2*b+1) ≤ nativeSupDist x y :=
    fun i hi => (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hi)).trans d
  have t := many_centers (a := nativeSupDist x y + b) hs cov hx hy _ h
    (fun i hi => Nat.add_le_add_right (h i hi) b)
  exact (Nat.not_succ_le_self _) (t.trans (Finset.card_filter_le ..))

theorem spaced (s : Finset (Site n)) (a : ℕ) :
    ∃ w ⊆ s, (∀ x ∈ w, ∀ y ∈ w, x ≠ y → a < nativeSupDist x y) ∧ s ⊆ region a w := by
  classical
  let eligible (w : Finset (Site n)) := ∀ x ∈ w, ∀ y ∈ w, x ≠ y → a < nativeSupDist x y
  have empty : ∅ ∈ s.powerset.filter eligible := by simp [eligible]
  obtain ⟨w,hw,maximal⟩ := Finset.exists_max_image _ Finset.card ⟨_,empty⟩
  obtain ⟨sw,hw⟩ := Finset.mem_filter.mp hw
  have sub := Finset.mem_powerset.mp sw
  refine ⟨w,sub,hw,?_⟩
  intro x hx
  by_contra e
  have far (y) (hy : y ∈ w) : a < nativeSupDist y x :=
    lt_of_not_ge fun t => e (mem_region.mpr ⟨y,hy,t⟩)
  have fresh : x ∉ w := fun h => by simpa [distance_self] using far x h
  have h : eligible (insert x w) := by
    intro u hu v hv ne
    rcases Finset.mem_insert.mp hu with rfl|gu <;> rcases Finset.mem_insert.mp hv with rfl|gv
    · exact (ne rfl).elim
    · rw [distance_symm]; exact far _ gv
    · exact far _ gu
    · exact hw _ gu _ gv ne
  have t := maximal (insert x w) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx sub),h⟩)
  rw [Finset.card_insert_of_notMem fresh] at t
  omega

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.diameter
#print axioms XuGap.OccupiedCover.spaced
