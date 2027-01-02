import ConnectedGas.Alphabet

/-! Uniformly sum over all ordered lengths and labels using only the declared site tests on finite selections. The cutoff on the number of occurrences is removed. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open PhysicalKeys
variable {I T : Type} [DecidableEq T] {n : ℕ}
    (A : I → Finset T) (S : Finset T) (s : T)
variable (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)

variable {a R r : ℝ} (ha : 0 ≤ a)
    (localSum : ∀ s (K : Finset I), (∀ i ∈ K, s ∈ A i) →
      ∑ i ∈ K, p i * Real.exp (a * (A i).card) ≤ R)
    (hr : 0 ≤ r) (u : r ≤ 1) (cap : R ≤ r*(Real.exp a - 1))

include localSum in
theorem restricted_site (K : Finset I) (z : T) :
    ∑ i : K, (if z ∈ A i then p i * Real.exp (a * (A i).card) else 0) ≤ R := by
  have h := localSum z (K.filter fun i => z ∈ A i) fun _ e => (Finset.mem_filter.mp e).2
  rw [Finset.sum_filter] at h
  rw [Finset.univ_eq_attach]
  exact (Finset.sum_attach K (fun i => if z ∈ A i then p i *
    Real.exp (a * (A i).card) else 0)).trans_le h

include hp ha localSum hr u cap in
theorem selected (d : ℕ) (v : Finset (orders I)) :
    ∑ t ∈ v, value A s p d t ≤ R * r^d := by
  obtain ⟨K,m,h⟩ := restrict_words v
  rw [h]
  simp only [restricted_value]
  exact finite_orders (A ∘ Subtype.val) s (p ∘ Subtype.val)
    (fun i : K => hp i.val) ha (restricted_site A p localSum K) hr u cap d m

include hp ha localSum hr u cap in
theorem absolute (d : ℕ) :
    Summable (value A s p d) ∧ (∑' t, value A s p d t) ≤ R * r^d := by
  have nn := value_nn A s p hp d
  have sub := selected A s p hp ha localSum hr u cap d
  exact ⟨summable_of_sum_le nn sub,Real.tsum_le_of_sum_le nn sub⟩

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.restricted_site
#print axioms XuGap.ConnectedGas.selected
#print axioms XuGap.ConnectedGas.absolute
