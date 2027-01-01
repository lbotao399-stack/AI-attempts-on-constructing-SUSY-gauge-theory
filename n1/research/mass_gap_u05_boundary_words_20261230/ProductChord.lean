import BoundaryWords.Fourth

/-! A product of increasing affine factors lies below its endpoint chord, without any division by the constant terms. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {I : Type} {x f g : I → ℝ} {s : Finset I}
variable {r a b c t : ℝ}

theorem chord_product (hr : 0 ≤ r) (p : ∀ i, 0 ≤ x i)
    (e : ∀ i, x i ≤ f i) (h : ∀ i, f i ≤ g i)
    (u : ∀ i, f i - x i ≤ r * (g i - x i)) (s : Finset I) :
    (∏ i ∈ s, f i) - (∏ i ∈ s, x i) ≤ r * ((∏ i ∈ s, g i) - (∏ i ∈ s, x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s a ih =>
    rw [Finset.prod_insert a,Finset.prod_insert a,Finset.prod_insert a]
    have z := mul_le_mul (u i) (Finset.prod_le_prod
      (s:=s) (fun j _ => (p j).trans (e j)) (fun j _ => h j))
      (Finset.prod_nonneg fun j _ => (p j).trans (e j))
      (mul_nonneg hr (sub_nonneg.mpr ((e i).trans (h i))))
    linarith only [z,mul_le_mul_of_nonneg_left ih (p i)]

theorem fourth_chord (p : 0 ≤ a) (e : a ≤ c) (hr : 0 ≤ r) (b : r ≤ 1) :
    r^4 * (c^4-a^4) ≤ (a + r*(c-a))^4 - a^4 := by
  have g (j : ℕ) (h : j ≤ 4) : 0 ≤ r^j-r^4 :=
    sub_nonneg.mpr (pow_le_pow_of_le_one hr b h)
  have q := sub_nonneg.mpr e
  have w : 0 ≤ 4*a^3*(c-a)*(r^1-r^4) + 6*a^2*(c-a)^2*(r^2-r^4) +
      4*a*(c-a)^3*(r^3-r^4) := by
    have g1 := g 1 (by omega)
    have g2 := g 2 (by omega)
    have g3 := g 3 (by omega)
    positivity
  linarith only [w]

#print axioms BoundaryWords.chord_product
#print axioms BoundaryWords.fourth_chord

end BoundaryWords
end
