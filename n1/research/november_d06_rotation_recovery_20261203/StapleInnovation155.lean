import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D06StapleInnovation155

theorem chordEnergy (a u : ℝ) :
    a^2 * (1 - (1 - 2*u^2)) = (2*a*u)^2/2 := by ring

theorem radialJacobian (a u v : ℝ) :
    (2*u*v)^2*a^3 = (2*a*u)^2 * (a*v) * v := by ring

theorem capLoss (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ 1 - Real.sqrt (max (1-u) 0) ∧
    1 - Real.sqrt (max (1-u) 0) ≤ u := by
  by_cases h : u ≤ 1
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have hx := Real.sq_sqrt (sub_nonneg.mpr h)
    have hx0 := Real.sqrt_nonneg (1-u)
    have hx1 : Real.sqrt (1-u) ≤ 1 := by nlinarith
    constructor
    · linarith
    · nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
  · rw [max_eq_right (by linarith), Real.sqrt_zero]
    constructor <;> linarith

-- Exact finite conditional variational entropy inequality ingredient (arbitrary positive law).
theorem weightedLog {I : Type*} [Fintype I] (p v : I → ℝ) (z : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hv : ∀ i, 0 < v i) (hz : 0 < z)
    (hp1 : ∑ i, p i = 1) (hmean : ∑ i, p i * v i = z) :
    (∑ i, p i * Real.log (v i)) ≤ Real.log z := by
  have hle (i : I) : p i * (Real.log (v i)-Real.log z)
      ≤ p i * v i / z - p i := by
    have h := Real.log_le_sub_one_of_pos (div_pos (hv i) hz)
    rw [Real.log_div (hv i).ne' hz.ne'] at h
    calc
      _ ≤ p i * (v i / z - 1) := mul_le_mul_of_nonneg_left h (hp i)
      _ = _ := by ring
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hle i
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, hp1,
    hmean, div_self hz.ne', one_mul] at hs
  linarith

theorem renyiKL {I : Type*} [Fintype I] (p q r : I → ℝ) (z : ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hr : ∀ i, 0 < r i)
    (hp1 : ∑ i, p i = 1) (hz : 0 < z) (hn : ∑ i, q i^2 / r i = z) :
    (∑ i, p i * Real.log (p i / r i)) ≤
      2 * (∑ i, p i * Real.log (p i / q i)) + Real.log z := by
  let v (i : I) := q i^2 / (p i*r i)
  have hm (i : I) : p i * v i = q i^2 / r i := by
    dsimp [v]
    field_simp [(hp i).ne', (hr i).ne']
  have hmean : ∑ i, p i*v i=z := by simpa only [hm] using hn
  have hj := weightedLog p v z (fun i => (hp i).le)
    (fun i => div_pos (sq_pos_of_pos (hq i)) (mul_pos (hp i) (hr i))) hz hp1 hmean
  have hrw (i : I) : p i * Real.log (v i) =
    p i * Real.log (p i/r i) - 2 * (p i * Real.log (p i/q i)) := by
    dsimp [v]
    rw [Real.log_div (pow_ne_zero _ (hq i).ne') (mul_ne_zero (hp i).ne' (hr i).ne'),
      Real.log_mul (hp i).ne' (hr i).ne', Real.log_pow,
      Real.log_div (hp i).ne' (hr i).ne', Real.log_div (hp i).ne' (hq i).ne']
    norm_num
    ring
  simp_rw [hrw, Finset.sum_sub_distrib, ← Finset.mul_sum] at hj
  linarith

#print axioms chordEnergy
#print axioms radialJacobian
#print axioms capLoss
#print axioms weightedLog
#print axioms renyiKL
end D06StapleInnovation155
