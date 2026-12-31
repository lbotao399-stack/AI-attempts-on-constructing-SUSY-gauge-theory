import ConnectedGas.Tail

/-! The index set includes every strictly positive multiplicity and every assignment to its ordered positions. Apply the connectivity test to this word alone. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open PhysicalKeys
variable {I T : Type} [DecidableEq T] {n : ℕ}
    (A : I → Finset T) (S : Finset T) (s : T)
variable (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
variable [Fintype I]

variable {a R : ℝ} (ha : 0 ≤ a)
    (priceAt : ∀ s, (∑ i, if s ∈ A i then p i * Real.exp (a * (A i).card) else 0) ≤ R)
    (small : 1+R ≤ Real.exp a)

abbrev orders (I : Type) := Σ n : ℕ, Fin (n+1) → I

def value (d : ℕ) (t : orders I) :=
  if d ≤ t.1 then term A {s} p t.2 else 0

open Classical in
omit [Fintype I] [DecidableEq T] in
theorem test (d : ℕ) (t : orders I) :
    value A s p d t = if d ≤ t.1 ∧ connected A s t.2 then price p t.2 else 0 := by
  by_cases e : d ≤ t.1 <;> simp [value,e,term,single]

omit [Fintype I] [DecidableEq T] in
include hp in
theorem value_nn (d : ℕ) (t : orders I) : 0 ≤ value A s p d t := by
  unfold value
  split
  · exact term_nn A _ _ hp _
  · exact le_rfl

include hp ha priceAt in
theorem finite_orders {r : ℝ} (hr : 0 ≤ r) (u : r ≤ 1) (cap : R ≤ r*(Real.exp a - 1))
    (d : ℕ) (v : Finset (orders I)) :
    ∑ t ∈ v, value A s p d t ≤ R*r^d := by
  classical
  let m := v.filter fun t => d ≤ t.1
  have id : ∑ t ∈ v, value A s p d t = ∑ t ∈ m, value A s p d t :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun t ht ne => if_neg
      (fun h => ne (Finset.mem_filter.mpr ⟨ht,h⟩))).symm
  let D := m.image Sigma.fst
  have lo : ∀ n ∈ D, d ≤ n := by
    intro n hn
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hn
    exact (Finset.mem_filter.mp ht).2
  have sub : m ⊆ D.sigma (fun n => (Finset.univ : Finset (Fin (n+1) → I))) :=
    fun t ht => Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ ht,Finset.mem_univ _⟩
  rw [id]
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => value_nn A s p hp d t)).trans ?_
  rw [Finset.sum_sigma]
  refine le_trans (Finset.sum_le_sum fun n hn => ?_) (finite_tail A s p hp ha priceAt hr u cap d D lo)
  simp only [value,if_pos (lo n hn),level,le_refl]

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.orders
#print axioms XuGap.ConnectedGas.value
#print axioms XuGap.ConnectedGas.test
#print axioms XuGap.ConnectedGas.value_nn
#print axioms XuGap.ConnectedGas.finite_orders
