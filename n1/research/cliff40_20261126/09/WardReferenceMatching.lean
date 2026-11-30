import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

namespace WardReferenceMatching

/-- A deterministic reference unit can be extracted and restored exactly.
No assertion that the residual is a local polymer gas. -/
theorem restore_unit {R : Type*} [CommRing R]
    (u v f : R) (h : u * v = 1) : u * (v * f) = f := by
  rw [← mul_assoc, h, one_mul]

/-- The same normalization is retained after two commuting deterministic
reference factors, given their two inverses. -/
theorem restore_two_units {R : Type*} [CommRing R]
    (u ui w wi f normInv : R)
    (hu : u * ui = 1) (hw : w * wi = 1) :
    (u*w) * (ui*wi*f*normInv) = f*normInv := by
  calc
    _ = (u*ui)*(w*wi)*(f*normInv) := by ring
    _ = _ := by rw [hu,hw]; simp

/-- After using both skew-kernel antisymmetry and exterior anticommutation,
the two cross terms are the same ordered term, not two independent contacts. -/
theorem ordered_cross {R : Type*} [Ring R]
    (x y c : R) (hxy : y*x = -(x*y)) :
    c*(x*y) + (-c)*(y*x) = 2*c*(x*y) := by
  rw [hxy]
  noncomm_ring

/-- Finite diagonal geometric sum remains bounded even with arbitrary
site occupation cap. -/
theorem diagonal_sum (a : ℝ) (ha : 0 ≤ a) (hhalf : a ≤ 1/2) (p : ℕ) :
    ∑ k ∈ Finset.range p, a^(k+1) ≤ 1-a^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ]
    have h : 0 ≤ a^p * (1-2*a) := mul_nonneg (pow_nonneg ha _) (by linarith)
    rw [pow_succ]
    linarith

/-- Sufficient explicit offsite budget. The premise is a numerical test at
physical radii, not an assertion that those radii satisfy it. -/
theorem offsite_half (a b e q : ℝ) (p : ℕ)
    (ha : 0 ≤ a) (hhalf : a ≤ 1/2) (hb : 0 ≤ b) (_he : 0 ≤ e)
    (hbudget : (e+1)*b ≤ 1/2)
    (hq : q ≤ (e + ∑ k ∈ Finset.range p, a^(k+1))*b) :
    q ≤ 1/2 := by
  have hd := diagonal_sum a ha hhalf p
  have hp : 0 ≤ a^p := pow_nonneg ha _
  have hs : e + ∑ k ∈ Finset.range p, a^(k+1) ≤ e+1 := by linarith
  exact hq.trans ((mul_le_mul_of_nonneg_right hs hb).trans hbudget)

/-- Coefficientwise quadratic radius scaling enters both diagonal and
offsite estimates. This is an upper bound only. -/
theorem radius_scaled_offsite (d o r e a b q : ℝ) (p : ℕ)
    (_hd : 0 ≤ d) (_ho : 0 ≤ o) (_hr : 0 ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (_he : 0 ≤ e)
    (had : a ≤ r^2*d) (hbo : b ≤ r^2*o)
    (hsmallD : r^2*d ≤ 1/2) (hsmallO : (e+1)*(r^2*o) ≤ 1/2)
    (hq : q ≤ (e + ∑ k ∈ Finset.range p, a^(k+1))*b) :
    q ≤ 1/2 := by
  apply offsite_half a b e q p ha (had.trans hsmallD) hb _he _ hq
  exact (mul_le_mul_of_nonneg_left hbo (by linarith : 0 ≤ e+1)).trans hsmallO

#print axioms restore_unit
#print axioms restore_two_units
#print axioms ordered_cross
#print axioms diagonal_sum
#print axioms offsite_half
#print axioms radius_scaled_offsite
end WardReferenceMatching
