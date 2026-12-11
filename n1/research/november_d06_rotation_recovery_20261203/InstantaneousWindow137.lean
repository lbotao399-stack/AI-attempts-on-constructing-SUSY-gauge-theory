import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace D06InstantaneousWindow137

/-- Same two arcs with a one-clock matched relative-site insertion. -/
theorem relative_clock (q w : ℝ) (t : ℕ) :
    q ^ t * (q*w) = q ^ (t+1) * w := by rw [pow_succ]; ring

/-- No ground-state multiplicity price in the moment implication. -/
theorem selected_moment {ι : Type*} (s : Finset ι) (r w : ι → ℝ)
    (k : ℕ) (a : ℝ) (ha : 0 ≤ a) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hr : ∀ i ∈ s, a ≤ r i) :
    a^k * (∑ i ∈ s, w i) ≤ ∑ i ∈ s, r i^k * w i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha (hr i hi) k) (hw i hi)

/-- Nested kept-interval product; both excluded tails retain their actual orientation. -/
theorem ordered_window {R : Type*} [Ring R] (A B f g u v : R)
    (fg : f*g=g) (uv : u*v=u) (fv : f*v=0) (ug : u*g=0) :
    A*B - A*(1-f-u)*(1-g-v)*B = A*(f+v)*B := by
  have h : (1-f-u)*(1-g-v) = 1-f-v := by
    calc
      _ = 1-g-v-f+f*g+f*v-u+u*g+u*v := by noncomm_ring
      _ = _ := by rw [fg, uv, fv, ug]; noncomm_ring
  calc
    _ = A*B-A*((1-f-u)*(1-g-v))*B := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

/-- Bound retained ratios using geometric bins without subtracting near exponents. -/
theorem inner_window (a r x m b : ℝ) (ha : 0 ≤ a)
    (hx : a*r ≤ x) (hx' : x ≤ r)
    (hb : 0 ≤ b) (hm : b*r ≤ m) (hm' : m ≤ a*(a*r)) :
    b*x ≤ m ∧ m ≤ a*x :=
  ⟨le_trans (mul_le_mul_of_nonneg_left hx' hb) hm,
   le_trans hm' (mul_le_mul_of_nonneg_left hx ha)⟩

/-- Temporary unbounded-source cap comparison uses both real tails. -/
theorem cap_difference {R : Type*} [Ring R] (P B : R) :
    B - P*B*P = (1-P)*B + P*B*(1-P) := by noncomm_ring

/-- Use the higher external input as Bessel reference on the active band. -/
theorem near_threshold (x r b a z : ℝ) (ha : 0 ≤ a)
    (hx : x ≤ r) (hb : a*r ≤ b) (hz : (a*a)*b ≤ z) :
    (a*a*a)*x ≤ z := by
  have h : a*x ≤ b := le_trans (mul_le_mul_of_nonneg_left hx ha) hb
  calc
    (a*a*a)*x = (a*a)*(a*x) := by ring
    _ ≤ (a*a)*b := mul_le_mul_of_nonneg_left h (mul_nonneg ha ha)
    _ ≤ z := hz

#print axioms relative_clock
#print axioms selected_moment
#print axioms ordered_window
#print axioms inner_window
#print axioms cap_difference
#print axioms near_threshold
end D06InstantaneousWindow137
