import TargetThinGluino.Prefix

/-! An arbitrary original-lattice polynomial inserted in the second factor. The derivative on the first factor vanishes identically. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

theorem second_gen (i : n) : subst second (gen i) = (gen (Sum.inr i) : Grass (n ⊕ n)) := by
  rw [subst_gen]
  simp [second, Matrix.one_apply]

theorem second_left (r : n) (W : Grass n) :
    deriv (Sum.inl r) (subst second W) = 0 := by
  induction W using grass_induction with
  | one => rw [map_one, Paper.deriv_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | smul c x hx => rw [map_smul, map_smul, hx, smul_zero]
  | mul x j hx =>
    rw [map_mul, second_gen, deriv_gen, hx, if_neg (by simp), zero_mul, sub_zero]

theorem second_right (r : n) (W : Grass n) :
    deriv (Sum.inr r) (subst second W) = subst second (deriv r W) := by
  induction W using grass_induction with
  | one => rw [map_one, Paper.deriv_one, Paper.deriv_one, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | smul c x hx => rw [map_smul, map_smul, hx, map_smul, map_smul]
  | mul x j hx =>
    rw [map_mul, second_gen, deriv_gen, hx, deriv_gen, map_sub, map_mul, second_gen]
    by_cases h : r = j <;> simp [h]

end
end TargetThinGluino

#print axioms TargetThinGluino.second_gen
#print axioms TargetThinGluino.second_left
#print axioms TargetThinGluino.second_right
