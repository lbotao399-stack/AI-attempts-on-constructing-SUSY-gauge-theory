import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace D06OddPressure153
/-- Invariance under the quarter-turn on an odd profile and its image. -/
theorem quarter_minor (d e c : ℚ) (h : d=e) (hc : c= -c) :
    c=0 ∧ d*e-c^2=d^2 := by
  have h0 : c=0 := by linarith
  constructor
  · exact h0
  · rw [←h, h0]; ring

/-- Adding a positive-semidefinite covariance increment cannot lower this minor. -/
theorem coarse_ball_minor (v a b c : ℚ) (hv : 0≤v) (ha : 0≤a) (hb : 0≤b)
    (hc : c^2≤a*b) : v^2≤(v+a)*(v+b)-c^2 := by
  nlinarith [mul_nonneg hv ha, mul_nonneg hv hb]

/-- The first difference of an even covariance is odd about the shifted midpoint. -/
theorem reflected_difference (h t : ℤ) (f : ℤ → ℚ) (hf : ∀ k, f (-k) = f k) :
    f ((-h-t)+t) - f (-h-t) = -(f (h+t)-f h) := by
  have h1 : (-h-t)+t = -h := by ring
  have h2 : -h-t = -(h+t) := by ring
  rw [h1, h2, hf h, hf (h+t)]; ring

/-- Finite telescoping of mixed increments along *any* chosen macroscopic path. -/
theorem path_error {n : ℕ} (f : ℕ → ℚ) (D : ℚ)
    (h : ∀ k<n, |f (k+1)-f k|≤D) : |f n - f 0| ≤ (n : ℚ)*D := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := ih (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self n)))
    have b := h n (Nat.lt_succ_self n)
    have id : f (n+1)-f 0 = (f (n+1)-f n)+(f n-f 0) := by ring
    rw [id]
    calc
      _ ≤ |f (n+1)-f n| + |f n-f 0| := abs_add_le _ _
      _ ≤ D+(n:ℚ)*D := add_le_add b a
      _ = ((n+1:ℕ):ℚ)*D := by push_cast; ring

/-- Exactly cancelling a parity-dependent constant in a four-entry sample. -/
theorem parity_drop (w0 w1 w2 w3 c0 c1 : ℚ) (x0 x1 x2 x3 : ℚ)
    (h0 : w0+w2=0) (h1 : w1+w3=0) :
    w0*x0+w1*x1+w2*x2+w3*x3 =
      w0*(x0-c0)+w1*(x1-c1)+w2*(x2-c0)+w3*(x3-c1) := by
  have h2 : w2 = -w0 := by linarith
  have h3 : w3 = -w1 := by linarith
  rw [h2, h3]; ring

#print axioms quarter_minor
#print axioms coarse_ball_minor
#print axioms reflected_difference
#print axioms path_error
#print axioms parity_drop
end D06OddPressure153
