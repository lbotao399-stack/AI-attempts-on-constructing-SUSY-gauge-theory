import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Four Wilson directions and a denominator-cleared scalar response

Here `star` is the adjoint. Each `vᵢ` is a complete directional Wilson
shift, including both spin projectors. The ring need not be commutative.
The physical specialization takes `b = (m+4) I` and `p = Pf(CD)/Pf(C) I`.
-/

namespace D05.Wilson

variable {R : Type*} [Ring R] [StarRing R]

/-- The complementary spin projectors commute with the colour/spatial
shift, including its scalar antiperiodic seam. -/
theorem directional_isometry (P Q T : R)
    (hP : star P = P) (hQ : star Q = Q)
    (hPP : P * P = P) (hQQ : Q * Q = Q) (hPQ : P * Q = 0)
    (hSum : P + Q = 1) (hPT : P * T = T * P) (hTQ : T * Q = Q * T)
    (hLeft : star T * T = 1) (hRight : T * star T = 1) :
    star (P * T + Q * star T) * (P * T + Q * star T) = 1 := by
  have hQP := congrArg star hPQ
  simp only [star_mul, hP, hQ, star_zero] at hQP
  have hQT := congrArg star hTQ
  simp only [star_mul, hQ] at hQT
  calc
    _ = star T * ((P * P) * T) + star T * ((P * Q) * star T) +
        (T * ((Q * P) * T) + T * ((Q * Q) * star T)) := by
          simp only [star_add, star_mul, hP, hQ, star_star]
          noncomm_ring
    _ = star T * (P * T) + T * (Q * star T) := by simp [hPP, hQQ, hPQ, hQP]
    _ = 1 := by
      rw [hPT, hQT, ← mul_assoc (star T) T P, hLeft, one_mul,
        ← mul_assoc T (star T) Q, hRight, one_mul, hSum]

def diffSquare (v w : R) : R := star (v - w) * (v - w)

def discrepancy (v₀ v₁ v₂ v₃ : R) : R :=
  diffSquare v₀ v₁ + diffSquare v₀ v₂ + diffSquare v₀ v₃ +
  diffSquare v₁ v₂ + diffSquare v₁ v₃ + diffSquare v₂ v₃

/-- Only the left isometry equation is needed for each direction. -/
theorem four_isometries (v₀ v₁ v₂ v₃ : R)
    (h₀ : star v₀ * v₀ = 1) (h₁ : star v₁ * v₁ = 1)
    (h₂ : star v₂ * v₂ = 1) (h₃ : star v₃ * v₃ = 1) :
    discrepancy v₀ v₁ v₂ v₃ =
      16 - star (v₀ + v₁ + v₂ + v₃) * (v₀ + v₁ + v₂ + v₃) := by
  unfold discrepancy diffSquare
  simp only [star_sub, star_add]
  rw [show (16 : R) = (16 : ℕ) • (1 : R) from (nsmul_one 16).symm]
  noncomm_ring [h₀, h₁, h₂, h₃]

/-- The real central diagonal and the unitary hopping discrepancy give the
exact Wilson operator combination, with its mixed products in order. -/
theorem wilson_operator (b v₀ v₁ v₂ v₃ : R)
    (hb : star b = b) (hbCentral : ∀ x : R, x * b = b * x)
    (h₀ : star v₀ * v₀ = 1) (h₁ : star v₁ * v₁ = 1)
    (h₂ : star v₂ * v₂ = 1) (h₃ : star v₃ * v₃ = 1) :
    let D := b - (v₀ + v₁ + v₂ + v₃)
    b * (D + star D) - star D * D =
      (b * b - 16) + discrepancy v₀ v₁ v₂ v₃ := by
  dsimp only
  rw [four_isometries v₀ v₁ v₂ v₃ h₀ h₁ h₂ h₃]
  generalize v₀ + v₁ + v₂ + v₃ = A
  simp only [star_sub, hb]
  noncomm_ring [hbCentral (star A)]

/-- A right cofactor equation suffices even at a zero of the scalar `p`.
No division, positivity, or inverse of `D` appears here. -/
theorem cleared_source (D K b p : R)
    (hbCentral : ∀ x : R, x * b = b * x)
    (hp : star p = p) (hpCentral : ∀ x : R, x * p = p * x)
    (hDK : D * K = p) :
    star K * (b * (D + star D) - star D * D) * K =
      p * (b * (K + star K) - p) := by
  have hAdj : star K * star D = p := by
    rw [← star_mul, hDK, hp]
  calc
    _ = (star K * b) * (D * K) + ((star K * b) * star D) * K -
          (star K * star D) * (D * K) := by noncomm_ring
    _ = b * (star K * (D * K) + (star K * star D) * K) -
          (star K * star D) * (D * K) := by rw [hbCentral (star K)]; noncomm_ring
    _ = (b * p) * (star K + K) - p * p := by
            rw [hDK, hAdj, hpCentral (star K)]
            noncomm_ring
    _ = p * (b * (K + star K) - p) := by
            rw [← hbCentral p]
            noncomm_ring

omit [StarRing R] in
theorem mass_coefficient (m : R) :
    (m + 4) * (m + 4) - 16 = m * (8 + m) := by
  noncomm_ring
  norm_num [zsmul_eq_mul]

/-- The denominator-cleared four-direction identity specializes at a
singular field without cancelling the Pfaffian scalar. -/
theorem wilson_minor (b p K v₀ v₁ v₂ v₃ : R)
    (hb : star b = b) (hbCentral : ∀ x : R, x * b = b * x)
    (hp : star p = p) (hpCentral : ∀ x : R, x * p = p * x)
    (h₀ : star v₀ * v₀ = 1) (h₁ : star v₁ * v₁ = 1)
    (h₂ : star v₂ * v₂ = 1) (h₃ : star v₃ * v₃ = 1)
    (hDK : (b - (v₀ + v₁ + v₂ + v₃)) * K = p) :
    star K * ((b * b - 16) + discrepancy v₀ v₁ v₂ v₃) * K =
      p * (b * (K + star K) - p) := by
  rw [← wilson_operator b v₀ v₁ v₂ v₃ hb hbCentral h₀ h₁ h₂ h₃]
  exact cleared_source _ _ _ _ hbCentral hp hpCentral hDK

#print axioms directional_isometry
#print axioms four_isometries
#print axioms wilson_operator
#print axioms cleared_source
#print axioms mass_coefficient
#print axioms wilson_minor

end D05.Wilson
