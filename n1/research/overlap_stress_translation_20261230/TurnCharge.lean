import CentralSpin

/-!
# Parity of the variations from central covariance on smooth vectors
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

theorem turn_Q (s : Seed T) (a : Fin 2) :
    turn T * T.Q a = -(T.Q a * turn T) := by
  have inv : ((-1 : SL2)⁻¹).1 = -1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change T.U.lor (-1) (T.Q a v) = -(T.Q a (turn T v) : T.H)
  rw [s.charge_lor, inv]
  fin_cases a <;> simp [Fin.sum_univ_two,turn]

theorem turn_Qb (s : Seed T) (a : Fin 2) :
    turn T * T.Qb a = -(T.Qb a * turn T) := by
  apply LinearMap.ext
  intro v
  have eq (w : T.U.smooth) :
      ⟪(w : T.H), (turn T (T.Qb a v) : T.H)⟫_ℂ =
      ⟪(w : T.H), ((-T.Qb a (turn T v) : T.U.smooth) : T.H)⟫_ℂ := by
    rw [← turn_adj, s.charge_star, Submodule.coe_neg, inner_neg_right,
      s.charge_star, ← turn_adj]
    have h := DFunLike.congr_fun (turn_Q s a) w
    simp only [Module.End.mul_apply,LinearMap.neg_apply] at h
    rw [h, Submodule.coe_neg, inner_neg_left, neg_neg]
  change turn T (T.Qb a v) = -T.Qb a (turn T v)
  rw [← sub_eq_zero]
  have h := eq (turn T (T.Qb a v) - -T.Qb a (turn T v))
  rw [← sub_eq_zero, ← inner_sub_right, ← Submodule.coe_sub, inner_self_eq_zero] at h
  exact Subtype.ext h

theorem turn_bracket {A : Type} [Ring A] {a v w y q : A}
    (o : a * q = -(q * a)) (f : a * v = w * a) (g : a * w = y * a) :
    a * (q * v - w * q) = -(q * w - y * q) * a := by
  rw [mul_sub, ← mul_assoc, ← mul_assoc, o, g, mul_assoc _ _ q, o]
  calc
    _ = -(q * (a * v)) + (y * q) * a := by noncomm_ring
    _ = _ := by rw [f]; noncomm_ring

theorem odd_variation (s : Seed T) (q : Module.End ℂ T.U.smooth)
    (δ : Module.End ℂ T.L) (o : turn T * q = -(q * turn T))
    (d : ∀ V h, q * T.field V h - T.field (T.par V) h * q = T.field (δ V) h)
    (V : T.L) : T.par (δ V) = -δ (T.par V) := by
  rw [← sub_eq_zero]
  apply s.field_injective
  intro h _
  rw [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, sub_eq_zero]
  suffices z : T.field (T.par (δ V)) h * turn T = -T.field (δ (T.par V)) h * turn T by
    simpa only [mul_assoc, twice, mul_one] using congrArg (fun Y => Y * turn T) z
  rw [← turn_field s, ← d, ← d]
  exact turn_bracket o (turn_field s V h) (turn_field s (T.par V) h)

#print axioms LocalStress.turn_Q
#print axioms LocalStress.turn_Qb
#print axioms LocalStress.turn_bracket
#print axioms LocalStress.odd_variation
end LocalStress
