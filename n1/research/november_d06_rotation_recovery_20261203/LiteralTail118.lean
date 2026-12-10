import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Finite algebra for the literal cutoff term realization, and the hard
    geometric/positive Gram estimates; analytic transfer, Haar/comass and
    gauge comparison are not claimed formalized. -/
namespace D06R118LiteralTail
open scoped BigOperators

theorem recover_right {R : Type*} [Ring R]
    (α δ B A u v : R) :
    α * (B*u + A*v) + δ*v = (α*B)*u + (δ+α*A)*v := by noncomm_ring

theorem recover_left {R : Type*} [Ring R]
    (α δ B A u v : R) :
    α*u + δ*(B*v - A*u) = (α-δ*A)*u + (δ*B)*v := by noncomm_ring

theorem mirror_compatible {R : Type*} [Ring R]
    (g j : R) (h : g*g = 1) : g*(g*j*g)*g=j := by
  calc
    _ = (g*g)*j*(g*g) := by noncomm_ring
    _ = j := by simp [h]

theorem finite_hard_arc_cancel (x : ℂ) (n t0 : ℕ) :
    (∑ j ∈ Finset.range n, x^(t0+j)) * (1-x) = x^t0*(1-x^n) := by
  simp_rw [pow_add, ← Finset.mul_sum, mul_assoc]
  rw [geom_sum_mul_neg]

theorem hard_denom_left (q z : ℝ) (hq : 0≤q) (hq' : q≤1/2) (hz : 0≤z) :
    (1/4:ℝ) ≤ (1-q)^2+q*z := by
  nlinarith [mul_nonneg hq hz, mul_nonneg (by linarith : 0≤1/2-q) (by linarith : 0≤3/2-q)]

theorem hard_denom_right (q z c : ℝ) (hq : 1/2≤q) (hc : 0≤c) (hcz : c≤z) :
    c/2 ≤ (1-q)^2+q*z := by
  nlinarith [sq_nonneg (1-q), mul_nonneg (by linarith : 0≤q) (sub_nonneg.mpr hcz),
    mul_nonneg hc (by linarith : 0≤q-1/2)]

theorem positive_gram_split (P R cr : ℝ) (hp : 0≤P) (hr : 0≤R)
    (h : cr^2≤P*R) : P+R+2*cr ≤ 2*(P+R) := by
  have hsum : 0≤P+R := add_nonneg hp hr
  by_contra hn
  push Not at hn
  have hpos : 0<2*cr := by linarith
  nlinarith [sq_nonneg (P-R), mul_pos (by linarith : 0<2*cr-(P+R))
    (by linarith : 0<2*cr+(P+R))]

theorem cutoff_squared_budget (β : ℝ) (hβ : 0≤β) :
    (3/4:ℝ)*β ≤ 2*(39/100)*β := by linarith

#print axioms recover_right
#print axioms recover_left
#print axioms mirror_compatible
#print axioms finite_hard_arc_cancel
#print axioms hard_denom_left
#print axioms hard_denom_right
#print axioms positive_gram_split
#print axioms cutoff_squared_budget
end D06R118LiteralTail

