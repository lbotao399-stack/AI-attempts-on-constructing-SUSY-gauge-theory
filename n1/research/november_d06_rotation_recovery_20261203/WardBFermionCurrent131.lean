import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
namespace D06WardBFermionCurrent131

-- B=(future-past)/2 and the original action differentiation gives -W.
theorem chronological_B {A : Type*} [Ring A] (D W : A) :
    -(W*D) - (-(D*W)) = D*W-W*D := by noncomm_ring

-- Four future/past signs at distinct raw links, no reordered W.
theorem double_B {A : Type*} [Ring A] (Dx Dy W : A)
    (hc : Dx*Dy=Dy*Dx) :
    Dx*Dy*W - Dy*W*Dx - Dx*W*Dy + W*Dx*Dy =
      Dx*(Dy*W-W*Dy) - (Dy*W-W*Dy)*Dx := by
  have hw : W*Dx*Dy = W*Dy*Dx := by
    rw [mul_assoc W Dx Dy,hc,← mul_assoc W Dy Dx]
  rw [hw]
  noncomm_ring

-- Noncommuting matrix jet form of L_x(V_y F), using only scalar m central.
theorem contact_product_rule {A : Type*} [Ring A]
    (v v1 v2 f f1 f2 m : A) (hm : m*v=v*m) :
    (v2*f + v1*f1 + v1*f1 + v*f2) + m*(v1*f+v*f1) =
      v*(f2+m*f1) + (v2+m*v1)*f + (v1*f1+v1*f1) := by
  calc
    _ = v2*f + v1*f1 + v1*f1 + v*f2 + m*v1*f + (m*v)*f1 := by noncomm_ring
    _ = _ := by rw [hm]; noncomm_ring

-- Bessel paired arc denominator price on a bounded-h interval:
-- h≤C(1-q) is the elementary bounded-gap conversion.
theorem hard_to_oscillator_ratio (h C q z : ℝ) (hh : 0≤h)
    (hC : 0≤C) (hq : 0≤q) (hq1 : q≤1) (hz : 0≤z)
    (hgap : h≤C*(1-q)) :
    h^2*((1-q)^2+q*z) ≤ C^2*(1+z)*(1-q)^2 := by
  have hden : 0≤ (1-q)^2+q*z := by nlinarith [mul_nonneg hq hz,sq_nonneg (1-q)]
  have hsq : h^2 ≤ C^2*(1-q)^2 := by
    have hp : 0≤C*(1-q) := mul_nonneg hC (sub_nonneg.mpr hq1)
    nlinarith [mul_nonneg (sub_nonneg.mpr hgap) (add_nonneg hp hh)]
  have hden2 : (1-q)^2+q*z≤1+z := by
    have ha : (1-q)^2≤1 := by nlinarith [mul_nonneg hq (sub_nonneg.mpr hq1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hq1) hz]
  calc
    _ ≤ C^2*(1-q)^2*((1-q)^2+q*z) :=
      mul_le_mul_of_nonneg_right hsq hden
    _ ≤ C^2*(1-q)^2*(1+z) :=
      mul_le_mul_of_nonneg_left hden2 (mul_nonneg (sq_nonneg C) (sq_nonneg (1-q)))
    _ = _ := by ring

#print axioms chronological_B
#print axioms double_B
#print axioms contact_product_rule
#print axioms hard_to_oscillator_ratio
end D06WardBFermionCurrent131
