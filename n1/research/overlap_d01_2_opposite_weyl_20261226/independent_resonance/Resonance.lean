import Lean

/-! Finite coefficient identities for #908 after clearing denominators.
No formal integration, spectral calculus, real asymptotics or induction on
the interacting renormalization group is asserted. -/
namespace Resonance

/-- Both local changes have even degree in the source algebra.
The two mixed experiments already include the other end's change. -/
theorem undo (a b c d x y : Int) :
    a + x*b + y*c + x*y*d - x*(b + y*d) - y*(c + x*d) + x*y*d = a := by
  simp only [Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Real part of the complex cross product of low and remaining readings.
Reversing both signs leaves the real interference unchanged. -/
theorem interference (l m h k : Int) :
    (l+h)*(l+h)+(m+k)*(m+k) =
      l*l + m*m + (h*h+k*k) + 2*(l*h+m*k) := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Outside near cancellation, a large reading costs its first absolute
moment times the threshold, paid out of the unfiltered square. -/
theorem price (r b t c : Nat) (large : b ≤ r) (detected : r ≤ c*t) :
    b*r ≤ c*c*(t*t) := by
  have p := Nat.mul_le_mul (Nat.le_trans large detected) detected
  rw [show c*c*(t*t) = c*t*(c*t) by ac_rfl]
  exact p

def truncated (b c : Nat) (p : Nat × Nat) :=
  if b ≤ p.1 ∧ p.1 ≤ c*p.2 then p.1 else 0

theorem finite_price (b c : Nat) (xs : List (Nat × Nat)) :
    b * (xs.map (truncated b c)).sum ≤
      c*c * (xs.map (fun p => p.2*p.2)).sum := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    apply Nat.add_le_add _ ih
    unfold truncated
    split
    · next h => exact price _ _ _ _ h.1 h.2
    · simp

/-- For an isolated line, the reverse triangle inequality detects it
if the product of its projections dominates the complementary norm.
All costs have a common cleared denominator. -/
theorem detect (l h t w : Nat)
    (tri : l ≤ h+t) (guard : 2*h ≤ w) (signal : w ≤ l) : l ≤ 2*t := by
  omega

/-- The maps at the two different cosines span the pure transverse and
the electric contributions. Here a,b encode integer multiples of the cosines. -/
theorem separate (x y a b : Int) :
    b*(x+a*y) - a*(x+b*y) = (b-a)*x ∧
    (x+a*y)-(x+b*y) = (a-b)*y := by
  simp only [Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  constructor <;> omega

/-- Cosine and sine identity in the positive-frequency half-symbol derivative.
Common denominator d. -/
theorem half_symbol (d c s : Int) (circle : c*c+s*s=d*d) :
    (d-c)*(d+c)=s*s := by
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_comm]
  omega

/-- If an involution acts as +1 on a low fiber, an odd operator on that
fiber vanishes. Coordinatewise integer version. -/
theorem odd_on_fixed (x : Int) (odd : x = -x) : x = 0 := by omega

#print axioms undo
#print axioms interference
#print axioms price
#print axioms finite_price
#print axioms detect
#print axioms separate
#print axioms half_symbol
#print axioms odd_on_fixed
end Resonance

namespace Resonance
/-- The exponent selected in the axial Fourier sum is interior to one period.
Use r=n/8 or r=n/4 and a width smaller than n/64. -/
theorem interior (n m r l : Int) (hm : 64*m ≤ n)
    (hr : n ≤ 8*r ∧ 4*r ≤ n)
    (hl : -4*(m-1) ≤ l ∧ l ≤ 4*(m-1)) :
    1 ≤ r-l ∧ r-l ≤ n-1 := by omega

/-- In the root average an exponent that is a multiple of n must be zero. -/
theorem alias (n r u k : Int) (hn : n > 0) (hr : 1 ≤ r ∧ r < n)
    (hu : 0 ≤ u ∧ u < n) (hk : u-r = k*n) : u = r := by
  by_cases z : k = 0
  · rw [z, Int.zero_mul] at hk
    omega
  by_cases t : k ≥ 1
  · have a := Int.mul_le_mul_of_nonneg_right t (Int.le_of_lt hn)
    rw [Int.one_mul] at a
    omega
  have t' : k ≤ -1 := by omega
  have a := Int.mul_le_mul_of_nonneg_right t' (Int.le_of_lt hn)
  rw [Int.neg_mul, Int.one_mul] at a
  omega
#print axioms interior
#print axioms alias
end Resonance
