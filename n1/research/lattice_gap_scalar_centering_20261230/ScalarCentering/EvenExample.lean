import ScalarCentering.Obstruction
import ScalarCentering.Covariance

namespace ScalarCentering

variable {t N : ℕ}

theorem reflect_zero {m : ℕ} [NeZero m] (i : Axis) : reflect i 0 (0 : Grid m) = 0 := by
  ext k
  by_cases h : k = i
  · subst k
    apply Nat.cast_injective (R := ℤ)
    simp [reflect, residue_value]
  · simp [reflect, Function.update_of_ne h]

theorem reflected_child (X : Box) (ht : t < N) (i : Axis) (r : Grid X.L) :
    reflect i 0 (embed X ht r) = embed X ht (reflect i 0 r) := by
  ext k
  by_cases h : k = i
  · subst k
    apply Nat.cast_injective (R := ℤ)
    simp only [reflect, Function.update_self, residue_value, embed, Nat.cast_mul, zero_sub]
    have hm : (0 : ℤ) < X.m (t+1) N := by exact_mod_cast (NeZero.pos (X.m (t+1) N))
    rw [child_factor X ht, Nat.cast_mul, ← neg_mul, mul_comm _ (X.m (t+1) N : ℤ),
      mul_comm (X.L : ℤ), Int.mul_emod_mul_of_pos _ _ hm, mul_comm]
  · simp [reflect, embed, Function.update_of_ne h]

theorem stencil_symmetry (X : Box) (ht : t < N) (ε : ℝ) (i : Axis)
    (v : Grid (X.m t N) → ℝ) :
    stencil X ht ε (fun r => v (reflect i 0 r)) = stencil X ht ε v := by
  simp only [stencil, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.proj_apply,
    LinearMap.sum_apply, reflect_zero, reflected_child]
  have he : (∑ x : Grid X.L, v (embed X ht (reflect i 0 x))) =
      ∑ x, v (embed X ht x) := Equiv.sum_comp (mirror X.L i 0) (fun r => v (embed X ht r))
  rw [he]

theorem example_even (X : Box) (ht : t < N) (ε : ℝ) (i : Axis) :
    Respects i LinearMap.id LinearMap.id ((exampleLevels X N ε).c t) := by
  intro r v
  have he : (fun k => (Pi.single (reflect i 0 r) v : Grid _ → ℝ) (reflect i 0 k)) =
      Pi.single r v := by
    funext k
    by_cases hk : k = r
    · subst k
      simp
    · have hne : reflect i 0 k ≠ reflect i 0 r :=
        fun h => hk ((mirror _ i 0).injective h)
      simp [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hne]
  simp only [exampleLevels, dif_pos ht, coefficients, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.single_apply, LinearMap.id_apply]
  have hw := stencil_symmetry X ht ε i (Pi.single (reflect i 0 r) v)
  rw [he] at hw
  rw [hw]

end ScalarCentering

#print axioms ScalarCentering.reflect_zero
#print axioms ScalarCentering.reflected_child
#print axioms ScalarCentering.stencil_symmetry
#print axioms ScalarCentering.example_even
