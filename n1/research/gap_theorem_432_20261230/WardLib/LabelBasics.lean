import GoT.Lib.Labels

/-! Small facts on labels, copied from `GoT.Lib.Labels` so that no port of that file is needed. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix

namespace GoT.WardLib

variable {T : Theory}

theorem eq_of_field (h : Core T) {V W : T.L} (e : ∀ f : Test, T.field V f = T.field W f) : V = W := by
  rw [← sub_eq_zero]
  exact h.field_injective _ fun f _ => by rw [map_sub, LinearMap.sub_apply, e, sub_self]

theorem par_par (V : T.L) : T.par (T.par V) = V := by
  rw [Theory.par, ← Module.End.mul_apply, ← map_mul]
  have : ((-1, -1) : SL2 × SL2) * (-1, -1) = 1 := by
    ext <;> simp
  rw [this]; simp

theorem par_rot (g : SL2 × SL2) (V : T.L) : T.par (T.rot g V) = T.rot g (T.par V) := by
  rw [Theory.par, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
  congr 2
  obtain ⟨a, b⟩ := g
  ext <;> simp

/-- Functionals separate labels. -/
theorem dual_ext {V W : T.L} (e : ∀ ℓ : T.L →ₗ[ℂ] ℂ, ℓ V = ℓ W) : V = W := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ; rw [map_sub, e, sub_self]

end GoT.WardLib
