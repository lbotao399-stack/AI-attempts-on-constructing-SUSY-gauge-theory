import XuGap.MatrixLink
import Mathlib.Algebra.Polynomial.Roots

/-!
# An arc of left translations separating every quaternionic trace level

Use stereographic coordinates on the moment curve. No nontrivial level
equation can vanish along this entire arc, including at trace zero.
-/

noncomputable section
open Polynomial
open scoped Quaternion
namespace XuGap

def arcRadius (t : ℝ) : ℝ := t^2 + t^4 + t^6

theorem arcDenominator_pos (t : ℝ) : 0 < 1 + arcRadius t := by
  unfold arcRadius
  positivity

def gaugeArc (t : ℝ) : GaugeSU :=
  ⟨⟨(1 - arcRadius t) / (1 + arcRadius t),2*t / (1 + arcRadius t),
    2*t^2 / (1 + arcRadius t),2*t^3 / (1 + arcRadius t)⟩,by
    apply unitary.mem_iff.mpr
    rw [Quaternion.star_mul_self,Quaternion.self_mul_star,Quaternion.normSq_def']
    suffices ((1-arcRadius t) / (1+arcRadius t))^2 +
        (2*t / (1+arcRadius t))^2 + (2*t^2 / (1+arcRadius t))^2 +
        (2*t^3 / (1+arcRadius t))^2 = 1 by
      simp [this]
    have ht := (arcDenominator_pos t).ne'
    field_simp
    unfold arcRadius
    ring⟩

def arcLevel (u : GaugeSU) (c t : ℝ) : ℝ :=
  (1 - arcRadius t) * (u:ℍ).re - 2*t*(u:ℍ).imI - 2*t^2*(u:ℍ).imJ -
    2*t^3*(u:ℍ).imK - c*(1+arcRadius t)

theorem arcLevel_rotation (u : GaugeSU) (c t : ℝ) :
    ((gaugeArc t * u : GaugeSU) : ℍ).re = c ↔ arcLevel u c t = 0 := by
  have he : ((gaugeArc t * u : GaugeSU) : ℍ).re - c = arcLevel u c t / (1+arcRadius t) := by
    change ((gaugeArc t:ℍ) * (u:ℍ)).re - c = _
    rw [Quaternion.mul_re]
    simp only [gaugeArc,arcLevel]
    have ht := (arcDenominator_pos t).ne'
    field_simp
    ring
  rw [← sub_eq_zero,he,div_eq_zero_iff,or_iff_left (arcDenominator_pos t).ne']

def arcPolynomial (u : GaugeSU) (c : ℝ) : ℝ[X] :=
  (1 - (X^2 + X^4 + X^6))*C (u:ℍ).re - 2*X*C (u:ℍ).imI -
    2*X^2*C (u:ℍ).imJ - 2*X^3*C (u:ℍ).imK - C c*(1+(X^2 + X^4 + X^6))

theorem arcPolynomial_eval (u : GaugeSU) (c t : ℝ) :
    (arcPolynomial u c).eval t = arcLevel u c t := by
  simp [arcPolynomial,arcLevel,arcRadius]
  ring

theorem arcPolynomial_ne (u : GaugeSU) (c : ℝ) : arcPolynomial u c ≠ 0 := by
  intro hp
  have he (t : ℝ) : arcLevel u c t = 0 := by
    rw [← arcPolynomial_eval,hp,eval_zero]
  have h0 := he 0
  have h1 := he 1
  have h2 := he (-1)
  have h3 := he 2
  have h4 := he (-2)
  norm_num [arcLevel,arcRadius] at h0 h1 h2 h3 h4
  have hz : (u:ℍ) = 0 := by
    apply Quaternion.ext <;> simp only [Quaternion.zero_re,Quaternion.zero_imI,
      Quaternion.zero_imJ,Quaternion.zero_imK] <;> linarith
  have hn := gaugeUnitNorm u
  rw [hz,norm_zero] at hn
  exact zero_ne_one hn

theorem arcLevel_finite (u : GaugeSU) (c : ℝ) : {t | arcLevel u c t = 0}.Finite := by
  simpa only [Polynomial.IsRoot,arcPolynomial_eval] using finite_setOf_isRoot (arcPolynomial_ne u c)

end XuGap

#print axioms XuGap.arcDenominator_pos
#print axioms XuGap.arcLevel_rotation
#print axioms XuGap.arcPolynomial_eval
#print axioms XuGap.arcPolynomial_ne
#print axioms XuGap.arcLevel_finite
