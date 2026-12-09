import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
/-! R102: noncommutative incidence and finite contact summation used after the
    Wilson Grassmann scaling EOM. Does not formalize that EOM or a decay estimate. -/
namespace D06R102Torque
def inc {R : Type*} [Ring R] (P H : R) := P*H + H*P

/-- Twice the incident hopping B has both endpoints; picking the central
site a second time does not change this sum of the two oriented blocks. -/
theorem siteIncident {R : Type*} [Ring R] (P H : R)
    (hp : P*P=P) (hh : P*H*P=0) : inc P (inc P H) = inc P H := by
  have h1 : P * (P*H) = P*H := by rw [← mul_assoc, hp]
  have h2 : H*P*P = H*P := by rw [mul_assoc, hp]
  have h3 : P*(H*P) = 0 := by rw [← mul_assoc, hh]
  simp only [inc, mul_add, add_mul, h1, h2, h3, hh, zero_add, add_zero]

/-- The complementary sites together contribute the identical remaining
incidence. For nearest-neighbor H they lie in the immediate shell. -/
theorem complementIncident {R : Type*} [Ring R] (P B : R)
    (hb : inc P B = B) : inc (1-P) B = B := by
  change P*B+B*P = B at hb
  unfold inc; rw [sub_mul, mul_sub, one_mul, mul_one]
  calc
    _ = B+B-(P*B+B*P) := by abel
    _ = B := by rw [hb]; abel

/-- The mass and coincident contributions are zero after multiplication by
the anchored test; a constant shell weight probes only the shell sum. -/
theorem shellContact {X R : Type*} [CommRing R] (s : Finset X) (w : X → R)
    (A q d c : R) (hs : (∑ x ∈ s,w x) = A*q - d) :
    0 * (A*q) + ∑ x ∈ s,c*w x = c*(A*q-d) := by
  rw [← Finset.mul_sum, hs, zero_mul, zero_add]
end D06R102Torque
