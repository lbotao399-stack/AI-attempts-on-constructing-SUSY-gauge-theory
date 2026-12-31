import ConnectedGas.Forest

/-! At a singleton the entire nonempty price is paid by the first selected vertex. The remaining components each meet its support. -/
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

include hp ha priceAt small in
theorem point (N : ℕ) : positive A {s} p N ≤ R := by
  cases N with
  | zero =>
    rw [positive,Finset.range_zero,Finset.sum_empty]
    refine (Finset.sum_nonneg ?_).trans (priceAt s)
    intro i _
    split
    · exact mul_nonneg (hp i) (Real.exp_pos _).le
    · exact le_rfl
  | succ N =>
    have h := one_site A {s} s p hp ha priceAt N
      (fun D => forest A D p hp ha priceAt small N)
    simpa only [Finset.erase_singleton,no_roots,Finset.card_empty,Nat.cast_zero,mul_zero,
      Real.exp_zero,one_mul,zero_add] using h

omit [DecidableEq T] in
include hp in
theorem term_sum_mono (D : Finset ℕ) (N : ℕ) (sub : D ⊆ Finset.range N) :
    ∑ n ∈ D, level A S p (n+1) ≤ positive A S p N :=
  Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => level_nn _ _ _ hp _)

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.point
#print axioms XuGap.ConnectedGas.term_sum_mono
