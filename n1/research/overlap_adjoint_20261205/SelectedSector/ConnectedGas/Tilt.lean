import ConnectedGas.Point

/-! An exact tilt of the single-vertex price rescales a word of length n by its nth power. No change is made to which support is incident. -/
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

omit [Fintype I] [DecidableEq T] in
theorem scale_term (r : ℝ) (w : Fin n → I) :
    term A S (fun i => r*p i) w = r^n * term A S p w := by
  unfold term
  split
  · simp only [price,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      mul_div_assoc]
  · rw [mul_zero]

omit [DecidableEq T] in
theorem scale_level (r : ℝ) (n : ℕ) :
    level A S (fun i => r*p i) n = r^n * level A S p n := by
  simp only [level,scale_term,Finset.mul_sum]

include hp ha priceAt small in
theorem tilted (r : ℝ) (hr : 0 ≤ r) (u : r ≤ 1) {d N : ℕ} (D : Finset ℕ)
    (sub : D ⊆ Finset.range N) (lo : ∀ n ∈ D, d ≤ n) :
    ∑ n ∈ D, level A {s} (fun i => r*p i) (n+1) ≤ r^(d+1) * R := by
  have z := (term_sum_mono A {s} p hp D N sub).trans (point A s p hp ha priceAt small N)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left z (pow_nonneg hr (d+1)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [scale_level]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr u (Nat.succ_le_succ (lo n hn)))
    (level_nn A {s} p hp _)

include priceAt in
theorem scaled_site (t : ℝ) (ht : 0 ≤ t) (s : T) :
    (∑ i, if s ∈ A i then t*p i * Real.exp (a*(A i).card) else 0) ≤ t*R := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (priceAt s) ht)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases e : s ∈ A i <;> simp [e,mul_assoc]

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.scale_term
#print axioms XuGap.ConnectedGas.scale_level
#print axioms XuGap.ConnectedGas.tilted
#print axioms XuGap.ConnectedGas.scaled_site
