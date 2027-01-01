import TargetBareDifferences.Directions

/-! The fixed derivative labels themselves, before evaluation, have the signed transformation law. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction

variable {M : Mat} {τ : SpinRead} {a b : Bare}

theorem moved_push (g : Frame M) (e : Compatible M τ) (i : Axis) (h : related M τ a b) :
    related M τ (push i a) (push (rotateAxis g i) b) := by
  refine assembled_rel g (F := fun w => writePath (i::w))
    (G := fun w => writePath (rotateAxis g i::w)) ?_
  exact fun w => moved_write g e (i::w) (moved_part g w h)

theorem moved_derivative (g : Frame M) (e : Compatible M τ) (i : Fin 4) (h : related M τ a b) :
    related M τ (derivative i a) ((g.sign i : ℂ) • derivative (g.perm i) b) := by
  have p := moved_push g e (i,false) h
  have q := moved_push g e (i,true) h
  have m := scale_rel (2 : ℂ)⁻¹ (by simp [map_ofNat]) e (minus_rel p q)
  rcases g.unit i with hi|hi
  · simpa [rotateAxis, hi, derivative] using m
  · simp only [rotateAxis, Equiv.coe_fn_mk, hi] at m
    have neg : (-1 : ℤ) ≠ 1 := by decide
    simp only [if_neg neg, Bool.not_true, Bool.not_false] at m
    simp only [hi, Int.cast_neg, Int.cast_one, neg_one_smul, derivative, LinearMap.smul_apply,
      LinearMap.sub_apply]
    rw [← smul_neg, neg_sub]
    exact m

theorem moved_coordinate (g : Frame M) (e : Compatible M τ) (k : ℕ) (i : Fin 4)
    (h : related M τ a b) :
    related M τ (coordinate k i a) ((g.sign i : ℂ) • coordinate k (g.perm i) b) := by
  have t := moved_embed g k (moved_derivative g e i (moved_prepare g e k h))
  rw [map_smul] at t
  exact t

theorem coordinate_axis (g : Frame M) (e : Compatible M τ) (k : ℕ) (i : Fin 4)
    (h : related M τ a b) :
    related M τ (coordinate k i a) (∑ j, (M j i : ℂ) • coordinate k j b) := by
  rw [Finset.sum_eq_single (g.perm i)]
  · simpa [g.entry] using moved_coordinate g e k i h
  · intro j _ hj; simp [g.entry, hj]
  · simp

end
end TargetBareDifferences

#print axioms TargetBareDifferences.moved_push
#print axioms TargetBareDifferences.moved_derivative
#print axioms TargetBareDifferences.moved_coordinate
#print axioms TargetBareDifferences.coordinate_axis
