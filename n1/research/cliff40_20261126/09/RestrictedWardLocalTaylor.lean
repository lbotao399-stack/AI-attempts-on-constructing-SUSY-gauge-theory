import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace RestrictedWardLocalTaylor
/-- Exact conditional renormalization when adding the next hard cut. -/
theorem hard_cut_identity (a b p : ℝ) (hp : p < 1) :
    (a-b)/(1-p)-a = -(b-a*p)/(1-p) := by
  have h : 1-p ≠ 0 := by linarith
  field_simp
  ring

/-- Both a small local bad probability and a spatial covariance
bound are simultaneously usable after geometric-mean reserve. -/
theorem combine_decay {v C D r d : ℝ}
    (hv : 0 ≤ v) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hr : v ≤ C*Real.exp (-2*r)) (hd : v ≤ D*Real.exp (-2*d)) :
    v^2 ≤ C*D*Real.exp (-2*(r+d)) := by
  have ht := mul_le_mul hr hd hv (mul_nonneg hC (Real.exp_pos _).le)
  nlinarith only [ht, show C*Real.exp (-2*r)*(D*Real.exp (-2*d)) =
    C*D*Real.exp (-2*(r+d)) by
      rw [show C*Real.exp (-2*r)*(D*Real.exp (-2*d)) =
        C*D*(Real.exp (-2*r)*Real.exp (-2*d)) by ring, ← Real.exp_add]
      congr 2
      ring]

/-- Smoothing scale exp(-κ d/2) buys spatial decay in BOTH the
weighted covariance and the boundary strip error. -/
theorem shell_exponent {k d : ℝ} (hk : 0 ≤ k) (hd : 0 ≤ d) :
    Real.exp (-(k*d)/2)+Real.exp (-(k*d)/4) ≤
    2*Real.exp (-(k*d)/4) := by
  have hh : Real.exp (-(k*d)/2) ≤ Real.exp (-(k*d)/4) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hk hd])
  linarith

/-- Convert support-separation diameter to an anchor sum with a
separate metric support-length allocation at a fixed order. -/
theorem anchor_reserve {k D M L : ℝ} (hk : 0 ≤ k) (h : M ≤ D+L) :
    Real.exp (-k*D) ≤ Real.exp (k*L)*Real.exp (-k*M) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hk (sub_nonneg.mpr h)]

/-- The fixed order-four interpolation remainder pays one contact
and three true perturbation factors, with physical row powers retained. -/
theorem interpolation_power (B eps R : ℝ) :
    (B^4*R^2)*(B^4*eps*R^3)^3 = B^16*eps^3*R^11 := by ring

#print axioms hard_cut_identity
#print axioms combine_decay
#print axioms shell_exponent
#print axioms anchor_reserve
#print axioms interpolation_power
end RestrictedWardLocalTaylor
