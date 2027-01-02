import TargetThinGluino.BareProduct

/-! Absence is expressed by invariance under the original Grassmann substitution setting a gluino coordinate to zero. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

theorem drop_deriv {n : Type*} [Fintype n] [DecidableEq n] (r : n) (W : Grass n) :
    deriv r (subst (Paper.drop r) W) = 0 := by
  induction W using grass_induction with
  | one => rw [map_one, Paper.deriv_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | smul c x hx => rw [map_smul, map_smul, hx, smul_zero]
  | mul x j hx =>
    rw [map_mul, drop_gen]
    split_ifs with h
    · rw [mul_zero, map_zero]
    · rw [deriv_gen, if_neg (Ne.symm h), hx, zero_mul, sub_zero]

def absent (i : Component N) (W : Grassmann N) : Prop :=
  ∀ j : Component N, j.1 = i.1 → j.2.2 = i.2.2 →
    subst (Paper.drop j) W = W

theorem absent_cut {i : Component N} {W : Grassmann N} (h : absent i W) :
    cutRow (charge N) i W = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases he : j.1 = i.1
  · by_cases hc : j.2.2 = i.2.2
    · have z := drop_deriv j W
      rw [h j he hc] at z
      simp only [z, smul_zero]
    · simp [charge, onSpin, Matrix.one_apply, Ne.symm hc]
  · simp [charge, onSpin, Ne.symm he]

theorem separated (hc : IsCutoff c)
    (i : Links N → Component N) (P : Links N → Rows (Component N))
    (W : Links N → Grassmann N) (hw : ∀ U, absent (i U) (W U)) :
    latticeIntegral β c (insert i P * W) = 0 := by
  rw [original_integral hc]
  have z : bareHit i P W = fun _ => 0 := by
    funext U
    rw [bareHit, absent_cut (hw U), mul_zero, smul_zero]
  rw [z]
  simp [latticeIntegral]

end
end TargetThinGluino

#print axioms TargetThinGluino.drop_deriv
#print axioms TargetThinGluino.absent
#print axioms TargetThinGluino.absent_cut
#print axioms TargetThinGluino.separated
