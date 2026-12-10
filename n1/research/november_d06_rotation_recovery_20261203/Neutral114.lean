import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! D06 R114. Finite projection, thermal-mask and radius bookkeeping.
No physical Hilbert space, lattice measure or continuum supplier is postulated. -/
open scoped BigOperators
namespace D06R114Neutral

theorem four_term_residual (ff fg gf gg : ℝ)
    (h₁ : ff = gf) (h₂ : fg = gg) : ff - fg - gf + gg = 0 := by linarith

theorem masked_thermal (I S : Finset ι) (hS : S ⊆ I)
    (w damp : ι → ℝ) (m E : ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hd : ∀ i ∈ I, 0 ≤ damp i)
    (hm : 0 < m) (hmask : ∀ i ∈ S, m ≤ damp i)
    (hE : ∑ i ∈ I, damp i * w i ≤ E) :
    ∑ i ∈ S, w i ≤ E / m := by
  apply (le_div_iff₀ hm).2
  rw [Finset.sum_mul]
  calc
    ∑ i ∈ S, w i * m ≤ ∑ i ∈ S, damp i * w i :=
      Finset.sum_le_sum fun i hi => by
        rw [mul_comm (w i)]
        exact mul_le_mul_of_nonneg_right (hmask i hi) (hw i (hS hi))
    _ ≤ ∑ i ∈ I, damp i * w i :=
      Finset.sum_le_sum_of_subset_of_nonneg hS
        (fun i hi _ => mul_nonneg (hd i hi) (hw i hi))
    _ ≤ E := hE

theorem restore_exponent (t H c b : ℝ) (h : t * H ≤ c * b^2 / 2) :
    Real.exp (t * H) * Real.exp (- (c * b^2)) ≤
    Real.exp (-(c * b^2 / 2)) := by
  rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith

theorem double_arc_mask (w s r : ℝ) (hw : 0 ≤ w) (hs : s ≤ 1)
    (hr : r ≤ 1) : s*w + r*w ≤ 2*w := by
  have q := mul_le_mul_of_nonneg_right hs hw
  have p := mul_le_mul_of_nonneg_right hr hw
  linarith

theorem angular_radius_product (k D d b : ℝ) (hd : d ≠ 0) :
    (k*d*b) * (D*b/d) = k*D*b^2 := by
  calc
    _ = ((k*D*b^2)*d)/d := by ring
    _ = _ := mul_div_cancel_right₀ _ hd

theorem good_log_derivative (x y m c e : ℝ) (h : x=m*y-c+e) :
    2*x-2*(m*y-c) = 2*e := by linarith

#print axioms four_term_residual
#print axioms masked_thermal
#print axioms restore_exponent
#print axioms double_arc_mask
#print axioms angular_radius_product
#print axioms good_log_derivative
end D06R114Neutral
