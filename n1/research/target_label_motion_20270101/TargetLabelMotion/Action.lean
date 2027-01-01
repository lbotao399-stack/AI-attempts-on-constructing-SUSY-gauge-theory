import TargetLabelMotion.Bare

/-! Intertwining for a specified rotation. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def respects (o : Ops V) (o' : Ops (Field → ℂ)) (j : (Field → ℂ) →ₗ[ℂ] V)
    (g : SL2 × SL2) : Prop := ∀ v, j (o'.rot g v) = o.rot g (j v)

variable {o : Ops V} {o' : Ops (Field → ℂ)} {j : (Field → ℂ) →ₗ[ℂ] V}
  {a b g : SL2 × SL2}

theorem respects.mul (ha : respects o o' j a) (hb : respects o o' j b) :
    respects o o' j (a * b) := by
  intro v
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb]

theorem respects.conjugate (hg : respects o o' j g) (ha : respects o o' j a)
    (eq : g * a = b * g) : respects o o' j b := by
  have h := hg.mul ha
  rw [eq] at h
  intro v
  specialize h (o'.rot g⁻¹ v)
  have e : o'.rot g (o'.rot g⁻¹ v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ← hg, e] at h
  exact h

def upper (z : ℂ) : SL2 := SpecialLinearGroup.transvection zero_ne_one z

def lower (z : ℂ) : SL2 := SpecialLinearGroup.transvection one_ne_zero z

theorem upper_add (z w : ℂ) : upper (z+w) = upper z * upper w :=
  SpecialLinearGroup.transvection_add _ _ _

theorem test_lorentz : TargetReconstruction.IsConj (upper 1) (upper 1) := by
  ext i j
  simp [upper, SpecialLinearGroup.transvection_coe, Matrix.single_apply, Matrix.one_apply]

theorem respects.natural (h : respects o o' j (upper 1, upper 1)) (n : ℕ) :
    respects o o' j (upper n,upper n) := by
  induction n with
  | zero =>
    have e : upper 0 = 1 := SpecialLinearGroup.transvection_coeff_zero _
    simp only [Nat.cast_zero, e]
    intro u
    change j (o'.rot 1 u) = o.rot 1 (j u)
    rw [map_one,map_one,Module.End.one_apply,Module.End.one_apply]
  | succ n ih =>
    rw [Nat.cast_succ, upper_add]
    simpa only [Prod.mk_mul_mk] using ih.mul h

end
end TargetLabelMotion

#print axioms TargetLabelMotion.respects.mul
#print axioms TargetLabelMotion.respects.conjugate
#print axioms TargetLabelMotion.upper_add
#print axioms TargetLabelMotion.test_lorentz
#print axioms TargetLabelMotion.respects.natural
