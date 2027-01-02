import RatioGas.Tilt

/-! The cluster weight includes the cover of the full union. The tail parameter counts distinct labels. -/
namespace XuGap.RatioGas
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
open scoped Classical
variable {I : Type} {m : ℕ} [NeZero m] (A : I → Finset (Site m))
  (S : Finset (Site m)) (z : Site m) (r : ℕ) {v : Finset I}
variable (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) {α R : ℝ} (ha : 0 ≤ α)
variable (hR : 0 < R) (b : budget A r p α R) (small : volume r*R ≤ 1)

variable (f : Finset I → ℝ) {C : ℝ} (hf : ∀ v, 0 ≤ f v)
  (maj : ∀ v, f v ≤ C * ∏ i ∈ v, p i) (hc : 0 ≤ C)

def anchored (α : ℝ) (d : ℕ) (v : Finset I) :=
  if attached A S v ∧ d ≤ v.card then
    f v * Real.exp (α * coverNumber r (S ∪ v.biUnion A)) else 0

def pointed (α : ℝ) (d : ℕ) (v : Finset I) :=
  if attached A {z} v ∧ d+1 ≤ v.card then
    f v * Real.exp (α * coverNumber r (v.biUnion A)) else 0

include hp ha hR small maj hc in
theorem pay {d : ℕ} (n : d ≤ v.card) {L B : ℕ}
    (e : L ≤ B + ∑ i ∈ v, coverNumber r (A i)) :
    f v * Real.exp (α * L) ≤ C * Real.exp (α * B) * (volume r*R)^d *
      ∏ i ∈ v, tilted A r p α R i := by
  have u : (L:ℝ) ≤ B + ∑ i ∈ v, (coverNumber r (A i):ℝ) := by exact_mod_cast e
  have t := tilt_nn A r p hp (α:=α) hR
  calc
    _ ≤ C * (∏ i ∈ v, p i) * Real.exp (α*(B + ∑ i ∈ v, (coverNumber r (A i):ℝ))) :=
      mul_le_mul (maj v) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left u ha))
        (Real.exp_nonneg _) (mul_nonneg hc (Finset.prod_nonneg fun i _ => hp i))
    _ = C * Real.exp (α * B) * ∏ i ∈ v, cost A r p α i := by
      rw [expand_cost,mul_add,Real.exp_add]
      ring
    _ ≤ _ := by
      rw [tilt_exact A r p hR v,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (mul_pos (positive _) hR).le small n)
        (mul_nonneg hc (Real.exp_nonneg _))) (Finset.prod_nonneg fun i _ => t i)

theorem collect {f g : Finset I → ℝ} (h : ∀ v, 0 ≤ f v) {B D : ℝ} (c : 0 ≤ B)
    (e : ∀ v, f v ≤ B * g v) (s : Summable g ∧ (∑' v, g v) ≤ D) :
    Summable f ∧ (∑' v, f v) ≤ B * D := by
  have z := s.1.mul_left B
  have t := Summable.of_nonneg_of_le h e z
  refine ⟨t,(t.tsum_le_tsum e z).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left s.2 c

end
end XuGap.RatioGas
#print axioms XuGap.RatioGas.anchored
#print axioms XuGap.RatioGas.pointed
#print axioms XuGap.RatioGas.pay
#print axioms XuGap.RatioGas.collect
