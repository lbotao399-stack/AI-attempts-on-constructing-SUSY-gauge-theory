import CompactTest

/-!
# Open spacelike cones and translations inside them
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

theorem spatial_add (x y : E4) : spatial (x+y) = spatial x + spatial y := rfl

theorem spatial_smul (r : ℝ) (x : E4) : spatial (r • x) = r • spatial x := rfl

theorem coord (j : Fin 4) : Continuous (fun x : E4 => x j) :=
  (continuous_apply j).comp (PiLp.continuous_equiv 2 (fun _ : Fin 4 => ℝ))

theorem continuous_spatial : Continuous spatial := by
  exact (PiLp.continuous_equiv_symm 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_pi fun i => coord i.succ)

def Cone (u z : E4) : Prop := ‖spatial u‖ * |z 0| < ⟪spatial u, spatial z⟫_ℝ

theorem cone_open (u : E4) : IsOpen {z : E4 | Cone u z} := by
  exact isOpen_lt (continuous_const.mul (coord 0).abs)
    (continuous_const.inner continuous_spatial)

theorem cone_norm {u z : E4} (h : Cone u z) : |z 0| < ‖spatial z‖ :=
  lt_of_mul_lt_mul_left (lt_of_lt_of_le h (real_inner_le_norm _ _)) (norm_nonneg _)

theorem cone_space {u x y : E4} (h : Cone u (x-y)) : (x 0-y 0)^2 < spaceSq (x-y) := by
  have z := cone_norm h
  rw [spatial_norm, PiLp.sub_apply] at z
  exact (Real.lt_sqrt (abs_nonneg _)).mp z |>.trans_eq' (sq_abs _).symm

theorem cone_add {u x y : E4} (h : Cone u x) (k : Cone u y) : Cone u (x+y) := by
  unfold Cone at *
  rw [spatial_add, inner_add_right, PiLp.add_apply]
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (norm_nonneg _)).trans_lt
    (by rw [mul_add]; exact add_lt_add h k)

theorem cone_ray {u x y : E4} (h : Cone u x) (k : Cone u y) {r : ℝ} (p : 0 ≤ r) :
    Cone u (x + r • y) := by
  rcases p.eq_or_lt with hr|hr
  · simpa only [← hr, zero_smul, add_zero] using h
  apply cone_add h
  unfold Cone at *
  rw [spatial_smul, real_inner_smul_right, PiLp.smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos hr, mul_left_comm]
  exact mul_lt_mul_of_pos_left k hr

theorem cone_flip {u x : E4} (h : Cone u x) : Cone (-u) (-x) := by
  unfold Cone at *
  have k (w : E4) : spatial (-w) = -spatial w := rfl
  simpa only [k, norm_neg, PiLp.neg_apply, abs_neg, inner_neg_left, inner_neg_right,
    neg_neg] using h

#print axioms OddLocal.spatial_add
#print axioms OddLocal.spatial_smul
#print axioms OddLocal.coord
#print axioms OddLocal.continuous_spatial
#print axioms OddLocal.Cone
#print axioms OddLocal.cone_open
#print axioms OddLocal.cone_norm
#print axioms OddLocal.cone_space
#print axioms OddLocal.cone_add
#print axioms OddLocal.cone_ray
#print axioms OddLocal.cone_flip
end OddLocal
