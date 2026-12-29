import CurrentOdd

/-!
# Locality of the variation of any even label
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

theorem commute_variation {A : Type} [Ring A] {v w q x : A}
    (a : x * v = v * x) (b : x * w = w * x)
    (c : x * (q * v - w * q) = (q * v - w * q) * x) :
    (q * x - x * q) * v = w * (q * x - x * q) := by
  rw [mul_sub, sub_mul, ← mul_assoc x w, b, mul_assoc q v, ← a] at c
  rw [sub_mul, mul_sub, mul_assoc q, mul_assoc x]
  rw [← sub_eq_zero]
  calc
    _ = q * (x * v) - w * q * x - (x * (q * v) - w * x * q) := by noncomm_ring
    _ = 0 := sub_eq_zero.mpr c.symm

def bracket (T : Theory) (f h : Test) (V : T.L) :
    T.L →ₗ[ℂ] Module.End ℂ T.U.smooth where
  toFun X := T.field X f * T.field V h - T.field (T.par V) h * T.field X f
  map_add' X Y := by simp only [map_add, LinearMap.add_apply, add_mul, mul_add]; abel
  map_smul' c X := by
    simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, smul_sub,
      RingHom.id_apply]

theorem local_variation (s : Seed T) {f h : Test} (sep : Spacelike f h)
    (V X : T.L) (ev : T.par X = X) (q : Module.End ℂ T.U.smooth) (δ : Module.End ℂ T.L)
    (var : ∀ U g, q * T.field U g - T.field (T.par U) g * q = T.field (δ U) g) :
    bracket T f h V (δ X) = 0 := by
  have z := var X f
  rw [ev] at z
  change T.field (δ X) f * _ - _ * T.field (δ X) f = 0
  rw [← z, sub_eq_zero]
  apply commute_variation (s.local_even X V ev f h sep) (s.local_even X (T.par V) ev f h sep)
  rw [var]
  exact s.local_even X (δ V) ev f h sep

#print axioms LocalStress.commute_variation
#print axioms LocalStress.bracket
#print axioms LocalStress.local_variation
end LocalStress
