import Std

/-!
Cleared scalar algebra for the one-link adjoint noise estimate.
Use t = p/q, c = r/s and E x = m/s. The integral input is separate:
the Haar baseline at t = 0, spherical integration by parts, and the
paired tilt estimate. No quadrature exactness is asserted.
-/

namespace TerminalNoise

/-- In unit-quaternion coordinates the three diagonal entries of
Ad(g) have the signs (+,+,-,-), (+,-,+,-), (+,-,-,+). -/
theorem adjoint_trace (x y z w : Int) :
    (x*x+y*y-z*z-w*w) + (x*x-y*y+z*z-w*w) + (x*x-y*y-z*z+w*w) =
      4*(x*x) - (x*x+y*y+z*z+w*w) := by
  omega

/-- A table row contains a nonnegative mass times (4 x² - 1), and
the paired tilt cosh(t x). Use a common scale in each column. -/
structure Row where
  centered : Int
  tilt : Int

def total (f : Row → Int) : List Row → Int
  | [] => 0
  | x :: xs => f x + total f xs

/-- Threshold comparison at |x| = 1/2. This is the finite sum
counterpart of the pointwise comparison integrated against Haar. -/
theorem threshold (d : Int) (xs : List Row)
    (hs : ∀ x ∈ xs, (0 ≤ x.centered ∧ d ≤ x.tilt) ∨
                         (x.centered ≤ 0 ∧ x.tilt ≤ d)) :
    d * total Row.centered xs ≤ total (fun x => x.tilt*x.centered) xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have tail := ih (fun y hy => hs y (List.mem_cons_of_mem x hy))
    have point : d*x.centered ≤ x.tilt*x.centered := by
      rcases hs x (List.mem_cons_self) with h | h
      · exact Int.mul_le_mul_of_nonneg_right h.2 h.1
      · have hi := Int.mul_le_mul_of_nonneg_right h.2
          (show 0 ≤ -x.centered by have := h.1; omega)
        rw [Int.mul_neg, Int.mul_neg] at hi
        omega
    simp only [total, Int.mul_add]
    exact Int.add_le_add point tail

theorem tilted_nonneg (d : Int) (xs : List Row)
    (hs : ∀ x ∈ xs, (0 ≤ x.centered ∧ d ≤ x.tilt) ∨
                         (x.centered ≤ 0 ∧ x.tilt ≤ d))
    (hzero : total Row.centered xs = 0) :
    0 ≤ total (fun x => x.tilt*x.centered) xs := by
  have hi := threshold d xs hs
  rwa [hzero, Int.mul_zero] at hi

/-- Paired radial weights at y = k/l with 0 ≤ y ≤ 1.
For the two weights a,b proportional to exp(±t y), the last premise
is exp(2 t y) ≥ 1 + 2 t y. The conclusion is the pointwise lower
bound y tanh(t y) ≥ t y² / (1+t), with denominators removed. -/
theorem paired_tilt (p q k l a b : Int) (hp : 0 ≤ p) (hq : 0 < q)
    (hk : 0 ≤ k) (hl : 0 < l) (hkl : k ≤ l) (hb : 0 ≤ b)
    (hexp : 2 * (p*k*b) ≤ q*l*(a-b)) :
    p*k*k*(a+b) ≤ (p+q)*l*k*(a-b) := by
  have hnon : 0 ≤ a-b := by
    apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hq hl)
    rw [Int.mul_zero]
    exact Int.le_trans (Int.mul_nonneg (by decide)
      (Int.mul_nonneg (Int.mul_nonneg hp hk) hb)) hexp
  have hmono := Int.mul_le_mul_of_nonneg_right
    (Int.mul_le_mul_of_nonneg_left hkl hp) hnon
  have h : p*k*(a+b) ≤ (p+q)*l*(a-b) := by
    rw [Int.add_mul p q, Int.add_mul (p*l), Int.mul_add (p*k)]
    rw [Int.mul_sub (p*k)] at hmono
    omega
  rw [Int.mul_right_comm (p*k) k, Int.mul_right_comm ((p+q)*l) k]
  exact Int.mul_le_mul_of_nonneg_right h hk

/-- The two analytic inputs at positive t are kept distinct.
The zero-tilt implication is needed because the IBP equation then
does not constrain the second moment. -/
structure Moments (p q r s m : Int) : Prop where
  tilt : 0 ≤ p
  den : 0 < q
  scale : 0 < s
  baseline : p = 0 → 4*r = s
  radial : s ≤ 4*r
  ibp : p*(s-r) = 3*(q*m)
  paired : p*r ≤ (p+q)*m

variable {p q r s m : Int}

/-- (1+t)(1-c) ≥ 3c, including t = 0. -/
theorem second_moment (h : Moments p q r s m) :
    3*(q*r) ≤ (p+q)*(s-r) := by
  by_cases hzero : p = 0
  · have hb := h.baseline hzero
    rw [hzero, Int.zero_add, Int.mul_sub, ← hb, Int.mul_left_comm q 4]
    omega
  · have hp : 0 < p := by have := h.tilt; omega
    apply Int.le_of_mul_le_mul_left _ hp
    rw [Int.mul_left_comm p (p+q), h.ibp]
    have hi := Int.mul_le_mul_of_nonneg_left h.paired
      (Int.mul_nonneg (show (0 : Int) ≤ 3 by decide) (Int.le_of_lt h.den))
    calc
      p*(3*(q*r)) = 3*q*(p*r) := by ac_rfl
      _ ≤ 3*q*((p+q)*m) := hi
      _ = (p+q)*(3*(q*m)) := by ac_rfl

/-- The adjoint mean is λ I, with λ = (4r-s)/(3s). -/
def meanNum (r s : Int) : Int := 4*r - s

/-- 0 ≤ λ and (4+t)(1-λ) ≥ 4. -/
theorem spectral_gap (h : Moments p q r s m) :
    0 ≤ meanNum r s ∧ 4*(q*(3*s)) ≤ (p+4*q)*(3*s-meanNum r s) := by
  unfold meanNum
  constructor
  · have := h.radial
    omega
  · have hi := second_moment h
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub] at hi
    rw [Int.add_mul, Int.mul_sub p, Int.mul_sub p, Int.mul_sub (4*q),
        Int.mul_sub (4*q), Int.mul_left_comm p 3, Int.mul_left_comm p 4,
        Int.mul_left_comm q 3, Int.mul_left_comm (4*q) 3,
        Int.mul_left_comm (4*q) 4, Int.mul_assoc 4 q s, Int.mul_assoc 4 q r]
    omega

/-- For A = ‖w‖²+‖w'‖² and B = 2 Re ⟨w,Ad(Q)w'⟩ in common units,
this is 3s times the mean squared discrepancy after averaging the
random conjugation. B can have either sign. -/
def lossNum (r s A B : Int) : Int := 3*s*A - meanNum r s*B

theorem interpolation (r s A B : Int) :
    lossNum r s A B =
      (3*s - meanNum r s)*A + meanNum r s*(A-B) := by
  unfold lossNum
  rw [Int.sub_mul, Int.mul_sub]
  omega

/-- The inequality B ≤ A is the nonnegativity of the squared
discrepancy without noise. The lower bound is 4 A / (4 + t). -/
theorem one_edge_loss (h : Moments p q r s m) {A B : Int}
    (ha : 0 ≤ A) (hb : B ≤ A) :
    4*(q*(3*s))*A ≤ (p+4*q)*lossNum r s A B := by
  obtain ⟨hn, hg⟩ := spectral_gap h
  have ht : 0 ≤ p + 4*q := by have := h.tilt; have := h.den; omega
  have hd := Int.mul_nonneg ht (Int.mul_nonneg hn (show 0 ≤ A-B by omega))
  rw [interpolation, Int.mul_add, ← Int.mul_assoc (p+4*q) (3*s-meanNum r s) A]
  have := Int.mul_le_mul_of_nonneg_right hg ha
  omega

end TerminalNoise
