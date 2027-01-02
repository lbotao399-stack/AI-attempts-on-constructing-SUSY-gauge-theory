import RatioGas.Components

/-! Spend one cover unit on the cardinality of every support. Dividing by the volume bound times the site budget makes the remaining sum contractive. -/
namespace XuGap.RatioGas
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
open scoped Classical
variable {I : Type} {m : ℕ} [NeZero m] (A : I → Finset (Site m))
  (S : Finset (Site m)) (z : Site m) (r : ℕ) {v : Finset I}
variable (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) {α R : ℝ} (ha : 0 ≤ α)

def cost (α : ℝ) (i : I) := p i * Real.exp (α * coverNumber r (A i))

def budget (α R : ℝ) : Prop :=
  ∀ z (K : Finset I), (∀ i ∈ K, z ∈ A i) → ∑ i ∈ K, cost A r p (α+1) i ≤ R

def volume (r : ℕ) := (2*(r:ℝ)+1)^4

theorem positive (r : ℕ) : 0 < volume r := by unfold volume; positivity

def tilted (α R : ℝ) (i : I) := (volume r*R)⁻¹ * cost A r p α i

include hp in
theorem tilt_nn (hR : 0 < R) (i : I) : 0 ≤ tilted A r p α R i :=
  mul_nonneg (inv_nonneg.mpr (mul_pos (positive _) hR).le)
    (mul_nonneg (hp i) (Real.exp_nonneg _))

include hp in
theorem reserve (hR : 0 < R) (b : budget A r p α R)
    (z : Site m) (K : Finset I) (g : ∀ i ∈ K, z ∈ A i) :
    ∑ i ∈ K, tilted A r p α R i * Real.exp ((volume r)⁻¹*(A i).card) ≤ (volume r)⁻¹ := by
  have h := (mul_pos (positive r) hR)
  calc
    _ ≤ (volume r*R)⁻¹ * ∑ i ∈ K, cost A r p (α+1) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [tilted,cost,cost,mul_assoc,mul_assoc,← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr h.le)
      apply mul_le_mul_of_nonneg_left _ (hp i)
      rw [add_mul,one_mul]
      exact Real.exp_le_exp.mpr (add_le_add le_rfl (ConnectedGas.price_le r _))
    _ ≤ (volume r*R)⁻¹ * R := mul_le_mul_of_nonneg_left (b z K g) (inv_nonneg.mpr h.le)
    _ = _ := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ hR.ne',mul_one]

theorem tilt_exact (hR : 0 < R) (v : Finset I) :
    ∏ i ∈ v, cost A r p α i =
      (volume r*R)^v.card * ∏ i ∈ v, tilted A r p α R i := by
  simp only [tilted,Finset.prod_mul_distrib,Finset.prod_const,← mul_assoc,← mul_pow,
    mul_inv_cancel₀ (mul_pos (positive r) hR).ne',one_pow,one_mul]

theorem expand_cost (α : ℝ) (v : Finset I) :
    (∏ i ∈ v, cost A r p α i) =
      (∏ i ∈ v, p i)*Real.exp (α*(∑ i ∈ v, (coverNumber r (A i):ℝ))) := by
  simp only [cost,Finset.prod_mul_distrib,Finset.mul_sum,Real.exp_sum]

end
end XuGap.RatioGas
#print axioms XuGap.RatioGas.cost
#print axioms XuGap.RatioGas.budget
#print axioms XuGap.RatioGas.volume
#print axioms XuGap.RatioGas.positive
#print axioms XuGap.RatioGas.tilted
#print axioms XuGap.RatioGas.tilt_nn
#print axioms XuGap.RatioGas.reserve
#print axioms XuGap.RatioGas.tilt_exact
#print axioms XuGap.RatioGas.expand_cost
