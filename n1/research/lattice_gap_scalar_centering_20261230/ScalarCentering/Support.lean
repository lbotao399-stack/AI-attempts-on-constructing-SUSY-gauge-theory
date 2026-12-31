import ScalarCentering.Window

namespace ScalarCentering

variable {n : ℕ} [NeZero n] {a W : ℝ}
variable {E : Type*} [Zero E]

/-- Each nonzero value has some lift inside a box with fixed side W. -/
def Localized (d W : ℝ) (f : Point → E) : Prop :=
  ∃ b : Point, ∀ u, f u ≠ 0 → ∀ i : Axis,
    ∃ z : ℤ, u i + z * d ∈ Set.Icc (b i) (b i + W)

omit [NeZero n] in
theorem product_measure (ha : 0 < a) {D : ℝ} (s : Axis → Finset (Fin n))
    (hb : ∀ i, a * ((s i).card : ℝ) ≤ D) :
    a ^ 4 * ((Fintype.piFinset s).card : ℝ) ≤ D ^ 4 := by
  have h : (∏ i, a * ((s i).card : ℝ)) ≤ ∏ _ : Axis, D :=
    Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => hb i)
  rw [Fintype.card_piFinset, Nat.cast_prod]
  simpa [Finset.prod_mul_distrib, Axis] using h

/-- One choice of at most (W/a+1)^4 sites always suffices. -/
theorem local_sites (ha : 0 < a) (hW : 0 ≤ W) {f : Point → E}
    (hs : Localized (n * a) W f) (x : Point) :
    ∃ s : Finset (Grid n), a ^ 4 * (s.card : ℝ) ≤ (W + a) ^ 4 ∧
      ∀ k, f (x + site a k) ≠ 0 → k ∈ s := by
  obtain ⟨b, hb⟩ := hs
  let S (i : Axis) := hits n a W (b i) (x i)
  refine ⟨Fintype.piFinset S, product_measure ha S (fun i => hits_measure ha hW _ _), ?_⟩
  intro k hk
  refine Fintype.mem_piFinset.mpr (fun i => ?_)
  obtain ⟨z, hz⟩ := hb (x + site a k) hk i
  exact hits_mem ha (k i) z hz

theorem local_union (ha : 0 < a) (hW : 0 ≤ W) {f : Point → E}
    (hs : Localized (n * a) W f) (x y : Point) :
    ∃ s : Finset (Grid n), a ^ 4 * (s.card : ℝ) ≤ 2 * (W + a) ^ 4 ∧
      ∀ k, k ∉ s → f (x + site a k) = 0 ∧ f (y + site a k) = 0 := by
  obtain ⟨s, hs1, hs2⟩ := local_sites ha hW hs x
  obtain ⟨t, ht1, ht2⟩ := local_sites ha hW hs y
  refine ⟨s ∪ t, ?_, ?_⟩
  · apply le_trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le (α := ℝ) |>.mpr (Finset.card_union_le s t)) (by positivity))
    rw [Nat.cast_add, mul_add, two_mul]
    exact add_le_add hs1 ht1
  · intro k hk
    rw [Finset.mem_union, not_or] at hk
    exact ⟨Classical.byContradiction fun h => hk.1 (hs2 k h), Classical.byContradiction fun h => hk.2 (ht2 k h)⟩

end ScalarCentering

#print axioms ScalarCentering.product_measure
#print axioms ScalarCentering.local_sites
#print axioms ScalarCentering.local_union
