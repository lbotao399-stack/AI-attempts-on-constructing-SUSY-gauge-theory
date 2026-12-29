import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
Algebraic core of the quadratic jet comparison. Strip the nonzero
coefficients on the two arrows when computing the kernels.
-/
namespace BFJets
open Polynomial
noncomputable section

abbrev Jets (K : Type*) [CommRing K] := Polynomial (Polynomial K)
variable {K : Type*} [CommRing K] [IsDomain K]

/-- Exact middle term with the two symbols in the order D1, D2. -/
theorem middle (p q : Jets K) :
    X * p + C X * q = 0 ↔
      ∃! h : Jets K, p = -(C X * h) ∧ q = X * h := by
  constructor
  · intro rel
    have hd : X ∣ C X * q := by
      refine ⟨-p, ?_⟩
      calc
        _ = -(X * p) := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans rel)
        _ = X * -p := by ring
    have hh := X_dvd_iff.mp hd
    rw [coeff_C_mul] at hh
    obtain ⟨h, hq⟩ := X_dvd_iff.mpr ((mul_eq_zero.mp hh).resolve_left X_ne_zero)
    refine ⟨h, ⟨?_,hq⟩, fun k hk => mul_left_cancel₀ X_ne_zero (hk.2.symm.trans hq)⟩
    apply mul_left_cancel₀ X_ne_zero
    rw [hq] at rel
    calc
      X * p = -(C X * (X * h)) := eq_neg_of_add_eq_zero_left rel
      _ = X * -(C X * h) := by ring
  · rintro ⟨h,⟨rfl,rfl⟩,_⟩
    ring

omit [IsDomain K] in
/-- The only obstruction in the scalar slot is evaluation at the origin. -/
theorem last (p : Jets K) :
    (p.coeff 0).coeff 0 = 0 ↔ ∃ a b : Jets K, p = X * a + C X * b := by
  constructor
  · intro hp
    obtain ⟨h, hh⟩ := X_dvd_iff.mpr hp
    have hdiv : (X : Jets K) ∣ p - C (p.coeff 0) := by
      rw [X_dvd_iff, coeff_sub, coeff_C_zero, sub_self]
    obtain ⟨k, hk⟩ := hdiv
    exact ⟨k, C h, by rw [← hk, ← map_mul, ← hh, sub_add_cancel]⟩
  · rintro ⟨a,b,rfl⟩
    have hv := X_dvd_iff.mp (dvd_mul_right (X : Jets K) a)
    rw [coeff_add, hv, zero_add, coeff_C_mul]
    exact X_dvd_iff.mp (dvd_mul_right _ _)

/-- No relation in the first slot. -/
theorem first (h : Jets K) (hz : X * h = 0) : h = 0 :=
  (mul_eq_zero.mp hz).resolve_left X_ne_zero

/-- The second separated spin-row test after the first forces a syzygy.
The extra contribution from differentiating v is included. -/
theorem second_row [CharZero K] (m : ℕ) (h v₁ v₂ : Jets K)
    (hr : X * v₂ - C X * v₁ ≠ 0)
    (ht : (-(2:Jets K) * ((m:Jets K)+4)) * (-(C X * h) * v₁ + X * h * v₂)
      + 2 * ((m:Jets K)+1) * h * (X * v₂ - C X * v₁) = 0) : h = 0 := by
  have eq : (6:Jets K) * (h * (X * v₂ - C X * v₁)) = 0 := by
    calc
      _ = -((-(2:Jets K) * ((m:Jets K)+4)) * (-(C X * h) * v₁ + X * h * v₂)
          + 2 * ((m:Jets K)+1) * h * (X * v₂ - C X * v₁)) := by ring
      _ = 0 := by rw [ht, neg_zero]
  exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by norm_num))).resolve_right hr

section
variable {F : Type*} [Field F] [CharZero F]

/-- Converting both arrows, with general nonzero amplitudes and phase. -/
theorem convert (o m z s x f r k : F)
    (ho : o ≠ 0) (hz : z ≠ 0) (hs : s ≠ 0)
    (hx : x ≠ 0) (hf : f ≠ 0) :
    let A := 16 * o * f^2
    let B := s * z * f * x
    let G := m * x^2 / 4
    let Q := -(s * z * x) / f
    k * B / (2 * Q * A) = -k / (32 * o) ∧
      (-(2*s^2*r)/3) * G / (Q * B) = r * m / (6 * z^2) := by
  dsimp only
  have hq : -(s * z * x) / f ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hs hz) hx)) hf
  have ha : 16 * o * f^2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ho) (pow_ne_zero _ hf)
  have hb : s * z * f * x ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hs hz) hf) hx
  constructor
  · refine (div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hq) ha)
      (mul_ne_zero (by norm_num) ho)).mpr ?_
    field_simp
    ring
  · refine (div_eq_div_iff (mul_ne_zero hq hb)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))).mpr ?_
    field_simp
    ring

/-- The signed relative curvature relation is exactly equality of the
two normalized coefficients, without adjusting the scalar generator. -/
theorem agree_iff (o m z r k : F) (ho : o ≠ 0) (hz : z ≠ 0) :
    -k / (32 * o) = r * m / (6 * z^2) ↔ k = -(16/3)*o*m*r / z^2 := by
  constructor
  · intro h
    field_simp at h ⊢
    linear_combination -h / 2
  · intro h
    rw [h]
    field_simp
    ring

end
end
end BFJets

#print axioms BFJets.Jets
#print axioms BFJets.middle
#print axioms BFJets.last
#print axioms BFJets.first
#print axioms BFJets.second_row
#print axioms BFJets.convert
#print axioms BFJets.agree_iff
