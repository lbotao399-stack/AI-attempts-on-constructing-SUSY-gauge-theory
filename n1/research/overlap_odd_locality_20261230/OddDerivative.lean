import OddVariation

/-!
# Every derivative of an odd field anticommutes at spacelike separation
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open CurrentBalance

theorem odd_dd (s : Seed T) (d : Data T) (V W : T.L) (f g : Test)
    (h : Spacelike f g) (p : T.par V = -V) (q : T.par W = -W) (a b : Fin 2) :
    T.field V f * T.field (T.dd a b W) g + T.field (T.dd a b W) g * T.field V f = 0 := by
  have u := (varied s V (T.δb b W) f g h p
    (by rw [odd_bar s, q, map_neg, neg_neg]) a).1
  have v := (varied s V (T.δ a W) f g h p
    (by rw [odd_delta s, q, map_neg, neg_neg]) b).2
  have z : T.field V f * T.field (T.δ a (T.δb b W) + T.δb b (T.δ a W)) g +
      T.field (T.δ a (T.δb b W) + T.δb b (T.δ a W)) g * T.field V f = 0 := by
    simp only [map_add, LinearMap.add_apply, mul_add, add_mul]
    linear_combination (norm := abel) u + v
  rw [mixed s d] at z
  simp only [map_smul, LinearMap.smul_apply, mul_smul_comm, smul_mul_assoc, ← smul_add] at z
  exact (smul_eq_zero.mp z).resolve_left (ofReal_ne_zero.mpr s.a_pos.ne')

theorem odd_der (s : Seed T) (d : Data T) (V W : T.L) (f g : Test)
    (h : Spacelike f g) (p : T.par V = -V) (q : T.par W = -W) (μ : Fin 4) :
    T.field V f * T.field (T.der μ W) g + T.field (T.der μ W) g * T.field V f = 0 := by
  apply components (X := fun i => T.field V f * T.field (T.der i W) g +
    T.field (T.der i W) g * T.field V f) _ μ
  intro a b
  have z := odd_dd s d V W f g h p q a b
  simpa only [dd, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm, smul_add,
    Finset.sum_add_distrib] using z

#print axioms OddLocal.odd_dd
#print axioms OddLocal.odd_der
end OddLocal
