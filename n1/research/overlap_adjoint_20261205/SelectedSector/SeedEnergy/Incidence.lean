import SeedEnergy.Closure

/-! The same physical integer-radius ball controls comparison row size and column reuse in the two directions. -/
namespace XuGap.SeedEnergy
noncomputable section
open scoped BigOperators

open SeedBudget
variable {I Y : Type} [Fintype I] [Fintype Y] [PseudoMetricSpace Y] {A : ℝ}
    {g : I → Y} {k R : ℕ} {x : Y} (hv : volume Y)
    (sl : slots Finset.univ (fun i => {g i}) k)

def capacity (k R : ℕ) := k*(2*R+1)^4

include hv sl in
theorem ball (T : Finset I) (h : ∀ i ∈ T, dist (g i) x ≤ R) :
    T.card ≤ capacity k R := by
  have e := SeedAffected.in_balls g hv sl T {x} id (Nat.cast_nonneg R)
    (fun i hi => ⟨x,Finset.mem_singleton_self _,h i hi⟩)
  rw [Finset.card_singleton,Nat.cast_one,mul_one] at e
  unfold capacity
  exact_mod_cast e

include hv sl in
theorem incidence (w : I → ℝ) (T : Finset I) (h : ∀ i ∈ T, w i ≠ 0 → dist x (g i) ≤ R) :
    (T.filter fun i => w i ≠ 0).card ≤ capacity k R := by
  apply ball hv sl (x := x)
  intro i hi
  obtain ⟨ht,he⟩ := Finset.mem_filter.mp hi
  rw [dist_comm]
  exact h i ht he

include hv sl in
theorem row (w : I → ℝ) (h : ∀ i, w i ≠ 0 → dist x (g i) ≤ R)
    (hA : 0 ≤ A) (upper : ∀ i, w i ≤ A) : ∑ i, w i ≤ capacity k R*A := by
  have e := incidence hv sl w Finset.univ (fun i _ => h i)
  have b := Finset.sum_le_sum (s := Finset.univ.filter fun i => w i ≠ 0) (fun i _ => upper i)
  rw [Finset.sum_const,nsmul_eq_mul] at b
  refine le_trans ?_ (b.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) hA))
  rw [Finset.sum_filter]
  exact Finset.sum_le_sum fun i _ => by by_cases z : w i = 0 <;> simp [z]

end
end XuGap.SeedEnergy
#print axioms XuGap.SeedEnergy.capacity
#print axioms XuGap.SeedEnergy.ball
#print axioms XuGap.SeedEnergy.incidence
#print axioms XuGap.SeedEnergy.row
