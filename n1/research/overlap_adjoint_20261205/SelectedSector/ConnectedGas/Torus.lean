import ConnectedGas.Absolute
import OccupiedCover.Minimum

/-! The projected native torus uses the actual minimum connected ball count. Wrapping can only decrease the cardinality paid by one spare cover unit. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
variable {m : ℕ} [NeZero m] {I : Type} (A : I → Finset (Site m)) (s : Site m)
    (b : ℕ) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) {R : ℝ}
    (budget : ∀ s (K : Finset I), (∀ i ∈ K, s ∈ A i) →
      ∑ i ∈ K, p i * Real.exp (coverNumber b (A i)) ≤ R)

theorem size_le (D : Finset (Site m)) :
    D.card ≤ coverNumber b D * (2*b+1)^4 := by
  obtain ⟨K,_,sub,eq⟩ := realize b D
  rw [← eq]
  exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul K (actualSiteBall b) _
    (fun i _ => ballCard b i))

theorem price_le (D : Finset (Site m)) :
    ((2*(b:ℝ)+1)^4)⁻¹ * (D.card:ℝ) ≤ (coverNumber b D:ℝ) := by
  rw [inv_mul_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast size_le b D

include hp budget in
theorem by_site (z : Site m) (v : Finset I) (h : ∀ i ∈ v, z ∈ A i) :
    ∑ i ∈ v, p i * Real.exp (((2*(b:ℝ)+1)^4)⁻¹ * (A i).card) ≤ R :=
  (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (price_le b (A i))) (hp i)).trans (budget z v h)

include hp budget in
theorem torus_tail (small : (2*(b:ℝ)+1)^4 * R ≤ 1) (d : ℕ) :
    Summable (value A s p d) ∧
      (∑' t, value A s p d t) ≤ R * ((2*(b:ℝ)+1)^4 * R)^d := by
  have nn : 0 ≤ R := by simpa using budget s ∅ (by simp)
  let V := (2*(b:ℝ)+1)^4
  have pos : 0 < V := by unfold V; positivity
  have z : R ≤ (V*R)*(Real.exp (V⁻¹)-1) := by
    have e : V⁻¹ ≤ Real.exp (V⁻¹)-1 := by linarith [Real.add_one_le_exp (V⁻¹)]
    have g := mul_le_mul_of_nonneg_left e (mul_nonneg pos.le nn)
    rwa [mul_comm V R,mul_assoc,mul_inv_cancel₀ pos.ne',mul_one,mul_comm R V] at g
  exact absolute A s p hp (inv_nonneg.mpr pos.le) (by_site A b p hp budget)
    (mul_nonneg pos.le nn) small z d

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.size_le
#print axioms XuGap.ConnectedGas.price_le
#print axioms XuGap.ConnectedGas.by_site
#print axioms XuGap.ConnectedGas.torus_tail
