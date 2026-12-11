import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace D06LowHorizontal144
open Finset
open BigOperators

/-- A weighted variance identity for the derivative of normalized softmin weights.
No probabilistic independence is assumed. -/
theorem weightedVariance {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (m : ℝ)
    (hw : ∑ i ∈ s, w i = 1) (hm : ∑ i ∈ s, w i * x i = m) :
    ∑ i ∈ s, w i * (x i - m)^2 = (∑ i ∈ s, w i * (x i)^2) - m^2 := by
  have h : ∀ i, w i * (x i - m)^2 = w i * (x i)^2 - (2*m)*(w i*x i) + m^2*w i := by
    intro i
    ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hm, hw]
  ring

/-- The cross term in a partition of unity derivative is zero. -/
theorem cutoffIdentity {ι : Type*} (s : Finset ι) (c dc : ℝ) (r dr : ι → ℝ)
    (hr : ∑ i ∈ s, (r i)^2 = 1) (hd : ∑ i ∈ s, r i * dr i = 0) :
    ∑ i ∈ s, (dc * r i + c * dr i)^2 =
      dc^2 + c^2 * ∑ i ∈ s, (dr i)^2 := by
  have h : ∀ i, (dc * r i + c * dr i)^2 =
      dc^2*(r i)^2 + (2*dc*c)*(r i*dr i) + c^2*(dr i)^2 := by
    intro i
    ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, hr, hd]
  ring

/-- Integrating the pin estimates against the soft partition and absorbing half
of the total weighted norm requires only a scalar inequality. -/
theorem pinAbsorb (n good rest : ℝ) (h : n ≤ good+rest) (hg : good ≤ n/2) :
    n ≤ 2*rest := by linarith

/-- The uniform form bound plugs directly into the true spectral penalty. -/
theorem verticalFormPlug (q vstat grad normx a b c l p beta : ℝ)
    (hq : q ≤ a*vstat+b*grad+c*normx)
    (hv : vstat ≤ l/p*normx)
    (hg : grad ≤ (l+beta)*normx)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    q ≤ (a*(l/p)+b*(l+beta)+c)*normx := by
  calc
    q ≤ a*vstat+b*grad+c*normx := hq
    _ ≤ a*(l/p*normx)+b*((l+beta)*normx)+c*normx := by
      nlinarith [mul_le_mul_of_nonneg_left hv ha, mul_le_mul_of_nonneg_left hg hb]
    _ = _ := by ring

/-- Exact balancing of the squared vertical estimates at x = ell^{-2}.
The retained dispersion is proportional to x³. -/
theorem balanceSquared (x : ℝ) (hx : x > 0) :
    (x^3 / x) + x^2 = 2*x^2 := by
  have hh : x ≠ 0 := ne_of_gt hx
  field_simp
  ring

theorem scaleExponents :
    (1:ℚ)/2 - 1/12 = 5/12 ∧ (1:ℚ)/4 - 1/12 = 1/6 ∧
    (1:ℚ)/2 - 1/6 = 1/3 ∧ 2*(1:ℚ)/12 = 1/6 ∧ 2*(1:ℚ)/6 = 1/3 := by norm_num

section NC
variable {R : Type*} [Ring R]

/-- Isometric coordinates preserve every ordered product; no commutation is used. -/
theorem isometryProduct (w wt h k : R) (hw : wt*w=1) :
    (w*h*wt)*(w*k*wt) = w*(h*k)*wt := by
  calc
    (w*h*wt)*(w*k*wt) = w*h*(wt*w)*k*wt := by noncomm_ring
    _ = w*(h*k)*wt := by rw [hw,mul_one]; noncomm_ring

/-- Conjugating the full corrected resolvent pairing, not dropping high terms. -/
theorem isometryPair (w wt h u v : R) (hw : wt*w=1) :
    (v*wt)*(w*h*wt)*(w*u)=v*h*u := by
  calc
    (v*wt)*(w*h*wt)*(w*u)=v*(wt*w)*h*(wt*w)*u := by noncomm_ring
    _ = v*h*u := by simp [hw]
end NC

#print axioms weightedVariance
#print axioms cutoffIdentity
#print axioms pinAbsorb
#print axioms verticalFormPlug
#print axioms balanceSquared
#print axioms scaleExponents
#print axioms isometryProduct
#print axioms isometryPair
end D06LowHorizontal144
