import ConnectedGas.Moment

/-! One spare unit in the prescribed-site budget pays every intersection. The rest of the exponent survives on the union. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
variable {m : ℕ} [NeZero m] {I : Type} (A : I → Finset (Site m)) (s : Site m)
    (b : ℕ) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) {R : ℝ}
    (budget : ∀ s (K : Finset I), (∀ i ∈ K, s ∈ A i) →
      ∑ i ∈ K, p i * Real.exp (coverNumber b (A i)) ≤ R)

variable (cost : I → ℕ) (j : ℕ) {δ : ℝ} (hd : 0 ≤ δ)
    (hits : ∀ z (K : Finset I), (∀ i ∈ K, z ∈ A i) →
      ∑ i ∈ K, hitWeight b j (δ+1) z (A i) (cost i) * p i ≤ R)
    (small : (2*(b:ℝ)+1)^4 * R ≤ 1)

def wholePrice (δ : ℝ) (d : ℕ) (t : orders I) :=
  article b j δ (carrier A t.2) (∑ i, cost (t.2 i)) * value A s p d t

include hp in
theorem whole_nn (δ : ℝ) (d : ℕ) (t : orders I) :
    0 ≤ wholePrice A s b p cost j δ d t :=
  mul_nonneg (article_nn _ _ _ _ _) (value_nn _ _ _ hp _ _)

include hp hd in
theorem whole_le (d : ℕ) (t : orders I) :
    wholePrice A s b p cost j δ d t ≤ value A s (enhanced A b p cost j δ) d t := by
  classical
  rw [wholePrice,test,test]
  split
  next h =>
    have e := article_union A s b t.2 cost h.2 hd j
    simp only [price,enhanced,Finset.prod_mul_distrib,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right e
      (Finset.prod_nonneg fun i _ => hp _)) (Nat.cast_nonneg _)
  next => rw [mul_zero]

include hits in
theorem reserve (z : Site m) (v : Finset I) (hv : ∀ i ∈ v, z ∈ A i) :
    ∑ i ∈ v, enhanced A b p cost j δ i * Real.exp (coverNumber b (A i)) ≤ R := by
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) (hits z v hv)
  rw [enhanced,mul_right_comm,article_step,hitWeight,if_pos (hv i hi)]

include hp hd hits small in
theorem complete_tail (d : ℕ) :
    Summable (wholePrice A s b p cost j δ d) ∧
    (∑' t, wholePrice A s b p cost j δ d t) ≤ R * ((2*(b:ℝ)+1)^4 * R)^d := by
  have e := torus_tail A s b (enhanced A b p cost j δ)
    (fun i => mul_nonneg (article_nn _ _ _ _ _) (hp i))
    (reserve A b p cost j hits) small d
  have l := whole_le A s b p hp cost j hd d
  have sm := Summable.of_nonneg_of_le (whole_nn A s b p hp cost j δ d) l e.1
  exact ⟨sm,(sm.tsum_le_tsum l e.1).trans e.2⟩

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.wholePrice
#print axioms XuGap.ConnectedGas.whole_nn
#print axioms XuGap.ConnectedGas.whole_le
#print axioms XuGap.ConnectedGas.reserve
#print axioms XuGap.ConnectedGas.complete_tail
