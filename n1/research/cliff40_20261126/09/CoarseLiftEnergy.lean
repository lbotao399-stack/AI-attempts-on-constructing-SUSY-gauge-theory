import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

/-- Scalar end of the reference Schur energy estimate. d=‖v−Qψ‖²,
    E=Wilson energy, G=coarse covariant gradient sum. -/
theorem coarseGradientPrice (L d E G : ℝ)
    (hL : 3 ≤ L) (hd : 0 ≤ d)
    (hG : G ≤ 32*d + 4*L^2*E) :
    G ≤ 4*L^2*(d+E) := by
  have hL2 : 9 ≤ L^2 := by nlinarith
  have hk : 32 ≤ 4*L^2 := by linarith
  calc
    G ≤ 32*d + 4*L^2*E := hG
    _ ≤ (4*L^2)*d + 4*L^2*E := by
      exact add_le_add_left (mul_le_mul_of_nonneg_right hk hd) _
    _ = 4*L^2*(d+E) := by ring

/-- Abstract positive energy and next pin combine with the explicit
    min(1, 1/(4LC)) gap. This is scalar algebra, not a matrix proof. -/
theorem nextReferencePinPrice (L C n q g d : ℝ)
    (hL : 0 < L) (hC : 0 < C) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (hg : g ≤ 4*L*d) (hp : n ≤ q+C*g) :
    min 1 (1/(4*L*C)) * n ≤ q+d := by
  let k : ℝ := min 1 (1/(4*L*C))
  have hk0 : 0 ≤ k := le_min (by norm_num) (by positivity)
  have hk1 : k ≤ 1 := min_le_left _ _
  have hk2 : k ≤ 1/(4*L*C) := min_le_right _ _
  have hc : 0 < 4*L*C := by positivity
  have hkc : k*(4*L*C) ≤ 1 := (le_div_iff₀ hc).mp hk2
  change k*n ≤ q+d
  calc
    k*n ≤ k*(q+C*g) := mul_le_mul_of_nonneg_left hp hk0
    _ ≤ k*(q+C*(4*L*d)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hg hC.le) _) hk0
    _ = k*q + (k*(4*L*C))*d := by ring
    _ ≤ 1*q + 1*d :=
      add_le_add (mul_le_mul_of_nonneg_right hk1 hq) (mul_le_mul_of_nonneg_right hkc hd)
    _ = q+d := by ring

#print axioms coarseGradientPrice
#print axioms nextReferencePinPrice
