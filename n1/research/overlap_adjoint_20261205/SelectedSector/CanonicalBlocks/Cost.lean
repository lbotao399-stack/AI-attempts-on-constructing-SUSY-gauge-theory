import CanonicalBlocks.Price

/-! Uniform bound for the complete reduced list. The per-letter factor is at most one plus the retained letter price. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys

variable {F : Type} [DecidableEq F] {v r : ℝ}
    (hv : 0 ≤ v) (one : 1 ≤ r) (single : v ≤ r) (pair : v^2 + 1/2 ≤ r^2)

include hv one single pair in
theorem finite_price (m : List F) (w : List (F × Bool)) :
    mass v (reduceModes m w) ≤ r^w.length := by
  induction m generalizing w with
  | nil =>
    simp only [reduceModes,mass,price,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      List.length_nil,norm_one,pow_zero,mul_one,add_zero]
    exact one_le_pow₀ one
  | cons i m ih =>
    rw [reduceModes,mass_combine,sign_norm,one_mul]
    refine (mul_le_mul (mode_total one single pair i _) (ih (away i w))
      (mass_nonneg v hv _) (pow_nonneg (zero_le_one.trans one) _)).trans_eq ?_
    rw [← pow_add,bits_length]

include hv in
theorem reduce_cost (w : List (F × Bool)) : mass v (reduce w) ≤ (1+v)^w.length :=
  finite_price hv (by linarith) (by linarith) (by nlinarith) _ _

include hv in
theorem sharp_cost (w : List (F × Bool)) :
    mass v (reduce w) ≤ (max 1 (Real.sqrt (v^2+1/2)))^w.length := by
  have z : 0 ≤ v^2+1/2 := by positivity
  have eq := Real.sq_sqrt z
  have p := le_max_right (1:ℝ) (Real.sqrt (v^2+1/2))
  have g := Real.sqrt_nonneg (v^2+1/2)
  exact finite_price hv (le_max_left _ _) ((show v ≤ Real.sqrt (v^2+1/2) by nlinarith).trans p)
    (eq.symm.trans_le (pow_le_pow_left₀ g p 2)) _ _

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.finite_price
#print axioms XuGap.CanonicalBlocks.reduce_cost
#print axioms XuGap.CanonicalBlocks.sharp_cost
