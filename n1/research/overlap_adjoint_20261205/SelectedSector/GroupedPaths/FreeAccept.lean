import GroupedPaths.Cylinder

/-! Only outgoing choices consume the row bound. The unused part of each finite marginal is put at the free coordinate and is summed over exactly once at any forced acceptor. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators

variable {n : ℕ} {T : Fin n → Type} (skip : ∀ i, T i)
    (send : ∀ i, T i → Option (Fin n))

theorem free_accept_bound (s : Finset (∀ i, T i)) (p : ∀ i, T i → ℝ)
    (r : Fin n → ℝ) (hp : ∀ i x, 0 ≤ p i x) (pay : ∀ i, p i (skip i) = r i)
    (row : ∀ i (u : Finset (T i)), skip i ∉ u → ∑ x ∈ u, p i x ≤ r i)
    (valid : ∀ d ∈ s, forced skip send d) :
    (∑ d ∈ s, ∏ i, p i (d i)) ≤ ∏ i, r i := by
  classical
  let e := fun i => (s.image fun d => d i).erase (skip i)
  let E := fun i => insert (skip i) (e i)
  let f := fun (i : Fin n) (x : T i) =>
    if x = skip i then r i - ∑ y ∈ e i, p i y else p i x
  have miss (i : Fin n) : skip i ∉ e i := Finset.notMem_erase _ _
  have hf (i : Fin n) (x : T i) : 0 ≤ f i x := by
    unfold f
    split
    · exact sub_nonneg.mpr (row i _ (miss i))
    · exact hp i x
  have cost (i : Fin n) : ∑ x ∈ E i, f i x = r i := by
    have h : ∑ x ∈ e i, f i x = ∑ x ∈ e i, p i x := by
      apply Finset.sum_congr rfl
      intro x hx
      exact if_neg (Finset.mem_erase.mp hx).1
    rw [Finset.sum_insert (miss i), h]
    simp only [f, if_true, sub_add_cancel]
  have sub : s ⊆ Fintype.piFinset E := by
    intro d hd
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases h : d i = skip i
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr
        ⟨h, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩))
  have marginal (d : ∀ i, T i) (i : Fin n) :
      ∑ x ∈ rectangle skip d E i, f i x = p i (d i) := by
    by_cases h : d i = skip i
    · rw [rectangle, if_pos h, cost, h, pay]
    · rw [rectangle, if_neg h, Finset.sum_singleton]
      exact if_neg h
  have bound := rectangle_bound skip send s E f hf sub valid
  simp_rw [marginal, cost] at bound
  exact bound

theorem free_accept_total (s : Finset (∀ i, T i)) (p : ∀ i, T i → ℝ)
    (r : ℝ) (hp : ∀ i x, 0 ≤ p i x) (pay : ∀ i, p i (skip i) = r)
    (row : ∀ i (u : Finset (T i)), skip i ∉ u → ∑ x ∈ u, p i x ≤ r)
    (v : (∀ i, T i) → ℝ)
    (h : ∀ d, v d ≤ 0 ∨ (forced skip send d ∧ v d ≤ ∏ i, p i (d i))) :
    ∑ d ∈ s, v d ≤ r^n := by
  classical
  let t := s.filter (forced skip send)
  have valid : ∀ d ∈ t, forced skip send d := fun _ hd => (Finset.mem_filter.mp hd).2
  calc
    ∑ d ∈ s, v d ≤ ∑ d ∈ s, if forced skip send d then ∏ i, p i (d i) else 0 := by
      apply Finset.sum_le_sum
      intro d _
      rcases h d with hn | ⟨hd, hv⟩
      · split
        · exact hn.trans (Finset.prod_nonneg (fun i _ => hp i _))
        · exact hn
      · rwa [if_pos hd]
    _ = ∑ d ∈ t, ∏ i, p i (d i) := (Finset.sum_filter _ _).symm
    _ ≤ r^n := by
      simpa using free_accept_bound skip send t p (fun _ => r) hp pay row valid

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.free_accept_bound
#print axioms XuGap.GroupedPaths.free_accept_total
