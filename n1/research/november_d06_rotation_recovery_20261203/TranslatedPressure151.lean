import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Finite rational spectral residual identity. No sampled gauge law is formalized. -/
namespace D06TranslatedPressure151
variable {n : ℕ}

def pair (u v : Fin n → ℚ) : ℚ := ∑ i, u i * v i

theorem pair_symm (u v : Fin n → ℚ) : pair u v = pair v u := by
  simp only [pair, mul_comm]

theorem pair_sub_left (u v w : Fin n → ℚ) :
    pair (u-v) w = pair u w - pair v w := by
  simp [pair, sub_mul, Finset.sum_sub_distrib]

theorem pair_sub_right (u v w : Fin n → ℚ) :
    pair u (v-w) = pair u v - pair u w := by
  simp [pair, mul_sub, Finset.sum_sub_distrib]

theorem pair_smul_right (u v : Fin n → ℚ) (c : ℚ) :
    pair u (c • v) = c * pair u v := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem quadratic_residual
    (T : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ)) (e r : Fin n → ℚ) (l : ℚ)
    (hs : ∀ u v, pair u (T v) = pair v (T u))
    (he : T e = l • e) (ho : pair r (e-r) = 0) :
    pair e (T e) - pair (e-r) (T (e-r)) =
      2*l*pair r r - pair r (T r) := by
  have hr : pair r e = pair r r := by
    rw [pair_sub_right] at ho
    linarith
  have hx : pair r (T e) = l*pair r r := by rw [he,pair_smul_right,hr]
  rw [map_sub, pair_sub_left, pair_sub_right, pair_sub_right, hs e r, hx]
  ring

theorem quadratic_residual_bounds (loss l m s t : ℚ) (hs : 0≤s)
    (hl : 0≤l) (hlm : l≤m) (ht : 0≤t) (htm : t≤m*s)
    (h : loss = 2*l*s - t) : -(m*s) ≤ loss ∧ loss ≤ 2*m*s := by
  constructor <;> nlinarith [mul_nonneg hl hs, mul_nonneg (sub_nonneg.mpr hlm) hs]

theorem quadratic_physical_price : (-2:ℚ)+2*(5+1)/4=1 := by norm_num

#print axioms pair_symm
#print axioms pair_sub_left
#print axioms pair_sub_right
#print axioms pair_smul_right
#print axioms quadratic_residual
#print axioms quadratic_residual_bounds
#print axioms quadratic_physical_price
end D06TranslatedPressure151
