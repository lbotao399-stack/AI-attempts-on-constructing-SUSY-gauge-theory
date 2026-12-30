import OddMix

/-!
# Graph estimates uniform over translation averages
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open CurrentBalance GoT.Deriv Set

def p (T : Theory) (k : ℕ) (v : T.U.smooth) : ℝ := ‖(T.U.energy k v : T.H)‖

theorem p0 (v : T.U.smooth) : p T 0 v = ‖(v : T.H)‖ := by
  rw [p, PoincareRep.energy, pow_zero]; rfl

theorem move_p (v : T.U.smooth) (x : E4) (k : ℕ) :
    p T k (T.U.move x v) = p T k v := by
  rw [p, Point.move_energy]
  exact LinearIsometryEquiv.norm_map _ _

theorem p_sum (v w : T.U.smooth) (k : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    p T k ((a : ℂ) • v + (b : ℂ) • w) ≤ a * p T k v + b * p T k w := by
  simp only [p, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul]
  apply (norm_add_le _ _).trans
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha,
    abs_of_nonneg hb, le_refl]

theorem bound_mix (d : Data T) (V : T.L) (f : Test) (k : ℕ) :
    ∃ n : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ (A : Set E4) (g : Test), g ∈ mix f A →
      ∀ v, p T k (T.field V g v) ≤ B * p T n v := by
  obtain ⟨N,z⟩ := d.field_bound V
  obtain ⟨C,S,h⟩ := z k
  let b := C * S.sup (schwartzSeminormFamily ℂ E4 ℂ) f
  refine ⟨k+N, |b|+1, by positivity, fun A => ?_⟩
  apply mix_ind (fun g => ∀ v, p T k (T.field V g v) ≤ (|b|+1) * p T (k+N) v)
  · intro x _ v
    rw [fixed_translate d, move_p]
    have i : p T k (T.field V f (T.U.move (-x) v)) ≤ b * p T (k+N) (T.U.move (-x) v) :=
      h f _
    rw [move_p] at i
    exact i.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self b]) (norm_nonneg _))
  · intro g j h₁ h₂ a l ha hl e v
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    refine (p_sum _ _ _ a l ha hl).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left (h₁ v) ha)
      (mul_le_mul_of_nonneg_left (h₂ v) hl)).trans ?_
    rw [← add_mul, e, one_mul]

#print axioms OddLocal.p
#print axioms OddLocal.p0
#print axioms OddLocal.move_p
#print axioms OddLocal.p_sum
#print axioms OddLocal.bound_mix
end OddLocal
