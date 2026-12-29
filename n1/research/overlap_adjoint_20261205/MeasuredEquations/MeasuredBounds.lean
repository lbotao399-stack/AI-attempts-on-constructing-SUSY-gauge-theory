import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quantitative estimates. The inputs are inequalities on the actual readings,
so no inverse of a rate or a small physical null direction is used. -/

namespace XuGap.MeasuredWard

open Finset

variable {R I : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Absorb the error from a complementary reading. -/
theorem detector_absorb {b x y e : R} (hb : 0 < b) (hx : 0 ≤ x)
    (he : 2 * e ≤ b) (h : b * x ≤ y + e * (1 + x)) :
    x ≤ 2 * (y + e) / b := by
  rw [le_div_iff₀ hb]
  linarith only [h, mul_le_mul_of_nonneg_right he hx]

/-- Constant computed independently of cutoff, allowing different detector
lower bounds and different costs on each incident edge. -/
def detectorCost (pred : I → Finset I) (b base toll : I → R) (amp : I → I → R) :
    ℕ → I → R
  | 0, _ => 0
  | n+1, i => 2 * (base i +
      (∑ j ∈ pred i, detectorCost pred b base toll amp n j * amp j i) + toll i) / b i

/-- A bound with one small factor per selected slot in an entire incidence
recursion. An edge multiplies a predecessor weight by the additional factors
at its complementary arguments. Zero rates are permitted. -/
theorem detector_induction (pred : I → Finset I) (height : I → ℕ)
    (hpred : ∀ i, ∀ j ∈ pred i, height j < height i)
    (b base toll : I → R) (amp : I → I → R) (x e weight : I → R) (more : I → I → R)
    (hb : ∀ i, 0 < b i) (hx : ∀ i, 0 ≤ x i)
    (hamp : ∀ i, ∀ j ∈ pred i, 0 ≤ amp j i)
    (hm : ∀ i, ∀ j ∈ pred i, 0 ≤ more j i)
    (hw : ∀ i, ∀ j ∈ pred i, weight j * more j i = weight i)
    (he : ∀ i, 2 * e i ≤ b i) (het : ∀ i, e i ≤ toll i * weight i)
    (h : ∀ i, b i * x i ≤ base i * weight i +
      (∑ j ∈ pred i, x j * amp j i * more j i) + e i * (1 + x i))
    (n : ℕ) (i : I) (hn : height i < n) :
    x i ≤ detectorCost pred b base toll amp n i * weight i := by
  induction n generalizing i with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n ih =>
    let c := detectorCost pred b base toll amp n
    have hp : (∑ j ∈ pred i, x j * amp j i * more j i) ≤
        (∑ j ∈ pred i, c j * amp j i) * weight i := by
      rw [sum_mul]
      apply sum_le_sum
      intro j hj
      have hji : height j < n := Nat.lt_of_lt_of_le (hpred i j hj) (Nat.le_of_lt_succ hn)
      calc
        _ ≤ c j * weight j * amp j i * more j i :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (ih j hji) (hamp i j hj)) (hm i j hj)
        _ = c j * amp j i * (weight j * more j i) := by ring
        _ = c j * amp j i * weight i := by rw [hw i j hj]
    calc
      _ ≤ _ := detector_absorb (hb i) (hx i) (he i) (h i)
      _ ≤ 2 * (base i * weight i +
          (∑ j ∈ pred i, c j * amp j i) * weight i + toll i * weight i) / b i :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hp) (het i))
            (by exact zero_le_two)) (hb i).le
      _ = detectorCost pred b base toll amp (n+1) i * weight i := by
        rw [detectorCost]
        dsimp only [c]
        ring

/-- Weight five (9), with a quantitative margin for the low complement. -/
theorem complement_control {b C e x lo hi : R} (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hxsplit : x ≤ lo + hi) (he : 2 * e ≤ b) (h : b * lo ≤ e * x + C * hi) :
    b * x ≤ 2 * (b + C) * hi := by
  linarith only [h, mul_le_mul_of_nonneg_right he hx,
    mul_le_mul_of_nonneg_left hxsplit hb]

/-- The lower block cannot carry nearly all the unit coefficient norm. -/
theorem coefficient_control {s H low high w : R} (hs : 0 ≤ s)
    (hu : 1 ≤ low + high) (hsing : s * low ≤ w + H * high) (hw : 2 * w ≤ s) :
    s ≤ 2 * (s + H) * high := by
  linarith only [hsing, hw, mul_le_mul_of_nonneg_left hu hs]

/-- A positive reading survives normalization by a vector whose norm shrinks. -/
theorem normalized_reading {c z v upper t : R} (hv : 0 < v)
    (hz : 0 ≤ z) (ht : 0 ≤ t) (hc : c ≤ z) (h : v ≤ upper) :
    c * t ≤ upper * (z * t / v) := by
  rw [← mul_div_assoc, le_div_iff₀ hv]
  calc
    _ ≤ z * t * v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc ht) hv.le
    _ ≤ z * t * upper := mul_le_mul_of_nonneg_left h (mul_nonneg hz ht)
    _ = upper * (z * t) := mul_comm _ _

#print axioms detector_absorb
#print axioms detector_induction
#print axioms complement_control
#print axioms coefficient_control
#print axioms normalized_reading

end XuGap.MeasuredWard
