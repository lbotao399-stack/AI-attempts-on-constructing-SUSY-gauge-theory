import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace TrueFlatPhaseRelativeObstruction

/-- Exact square root factor for the complex tilted precision. Noncommutative
ring version: no commutation of local projector T with the square root L. -/
theorem tilt_inverse {R : Type*} [Ring R] (K L T U : R)
    (hK : K * L * L = 1) (hU : (1 - L*T*L)*U=1) :
    (K-T)*(L*U*L)=1 := by
  calc
    (K-T)*(L*U*L) = ((K*L)*(1-L*T*L))*U*L := by
      calc
        (K-T)*(L*U*L) = (K*L-T*L)*U*L := by noncomm_ring
        _ = (K*L-(K*L*L)*T*L)*U*L := by rw [hK, one_mul]
        _ = ((K*L)*(1-L*T*L))*U*L := by noncomm_ring
    _ = K*L*((1-L*T*L)*U)*L := by noncomm_ring
    _ = 1 := by rw [hU, mul_one, hK]

/-- The lower bound is multiplicative: no absolute approximation of two
potentially exponentially large source polynomials is required. -/
theorem relative_norm_lower (trueN leadN a b : ℝ)
    (ht : 0 ≤ trueN) (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha2 : a ≤ 2) (hb2 : b ≤ 2) (h : leadN ≤ trueN*a*b) :
    leadN/4 ≤ trueN := by
  have h1 : trueN*a ≤ trueN*2 := mul_le_mul_of_nonneg_left ha2 ht
  have h2 : trueN*a*b ≤ trueN*2*2 := by
    calc
      trueN*a*b ≤ trueN*2*b := mul_le_mul_of_nonneg_right h1 hb
      _ ≤ trueN*2*2 := mul_le_mul_of_nonneg_left hb2 (by positivity)
  linarith

/-- A relative inverse restores the leading insertion algebraically, with
two distinct normalizations and without commutativity of the algebra. -/
theorem restore_leading {R : Type*} [Monoid R] (leading p q qi pi : R)
    (hq : qi*q=1) (hp : p*pi=1) :
    (leading*p*qi)*q*pi=leading := by
  calc
    (leading*p*qi)*q*pi = leading*p*(qi*q)*pi := by simp only [mul_assoc]
    _ = leading := by rw [hq,mul_one,mul_assoc,hp,mul_one]

/-- Real-template split after subtracting phase constant and first derivative. -/
theorem real_template_split (phase c s d : ℝ)
    (h : phase ≤ c+s+1+d) :
    phase-1-d ≤ c+s := by linarith

#print axioms tilt_inverse
#print axioms relative_norm_lower
#print axioms restore_leading
#print axioms real_template_split
end TrueFlatPhaseRelativeObstruction
