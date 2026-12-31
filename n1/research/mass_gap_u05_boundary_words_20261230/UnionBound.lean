import BoundaryWords.SpectralShare

/-! Two finite product estimates control the contribution of all small modes, including simultaneous exact zeros. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {I : Type} {x f g : I → ℝ} {s : Finset I}
variable {r a b c t : ℝ}

theorem missing (h : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (s : Finset I) :
    1 - ∏ i ∈ s, (1-x i) ≤ ∑ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s t ih =>
    rw [Finset.prod_insert t,Finset.sum_insert t]
    have e : (∏ i ∈ s, (1-x i)) ≤ 1 :=
      Finset.prod_le_one (fun i _ => sub_nonneg.mpr (h i).2)
        (fun i _ => sub_le_self _ (h i).1)
    linarith only [ih,mul_le_of_le_one_right (h i).1 e]

theorem each_missing (h : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (s : Finset I)
    {i : I} (hi : i ∈ s) : x i ≤ 1 - ∏ i ∈ s, (1-x i) := by
  classical
  rw [← Finset.mul_prod_erase _ _ hi]
  have e : (∏ j ∈ s.erase i, (1-x j)) ≤ 1 :=
    Finset.prod_le_one (fun i _ => sub_nonneg.mpr (h i).2)
      (fun i _ => sub_le_self _ (h i).1)
  linarith only [mul_le_of_le_one_right (sub_nonneg.mpr (h i).2) e]

theorem fourth_loss (p : 0 ≤ a) (q : a ≤ 1) :
    1-a ≤ 1-a^4 ∧ 1-a^4 ≤ 4*(1-a) := by
  have f (i : ℕ) : a^i ≤ 1 := pow_le_one₀ p q
  constructor
  · simpa using sub_le_sub_left (pow_le_pow_of_le_one p q (show 1 ≤ 4 by decide)) 1
  · have g : 1+a+a^2+a^3 ≤ 4 := by linarith only [q,f 2,f 3]
    linarith only [mul_le_mul_of_nonneg_right g (sub_nonneg.mpr q)]

#print axioms BoundaryWords.missing
#print axioms BoundaryWords.each_missing
#print axioms BoundaryWords.fourth_loss

end BoundaryWords
end
