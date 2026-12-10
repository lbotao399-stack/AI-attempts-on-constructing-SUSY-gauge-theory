import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/- Finite noncommuting identities and Wilson tilt arithmetic; no analytic
   or probabilistic conclusion is postulated as a theorem. -/
namespace D06Central119

variable {R : Type*} [Ring R]

def actual : List (R × R) → R
  | [] => 1
  | (_,b)::xs => b * actual xs

def retained : List (R × R) → ℕ → R
  | [], _ => 1
  | (a,_)::xs, 0 => a * retained xs 0
  | (a,b)::xs, n+1 => a * retained xs (n+1) + (b-a) * retained xs n

def residual : List (R × R) → ℕ → R
  | [], _ => 0
  | (a,b)::xs, 0 => a * residual xs 0 + (b-a) * actual xs
  | (a,b)::xs, n+1 => a * residual xs (n+1) + (b-a) * residual xs n

theorem newton_exact (xs : List (R × R)) (n : ℕ) :
    actual xs = retained xs n + residual xs n := by
  induction xs generalizing n with
  | nil => simp [actual, retained, residual]
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    cases n with
    | zero =>
      simp only [actual, retained, residual]
      rw [ih 0]
      noncomm_ring
    | succ n =>
      simp only [actual, retained, residual]
      calc
        b * actual xs = a * (retained xs (n+1) + residual xs (n+1)) +
          (b-a) * (retained xs n + residual xs n) := by rw [← ih, ← ih]; noncomm_ring
        _ = _ := by noncomm_ring

theorem compress_V (q g h j : R) (h1 : q*j=0) (h2 : j*q=0) :
    (q-g)*j*(q-h) = g*j*h := by
  simp only [sub_mul, mul_sub, h1, zero_sub, neg_mul]
  rw [mul_assoc g j q, h2, mul_zero]
  noncomm_ring

theorem scaled_quad (s d m t : ℝ) (hs : 0 ≤ s) (ht1 : t ≤ 1)
    (hh : s^2+(1+s)*d^2 ≤ (s+m)^2) :
    (t*s)^2+(1+t*s)*(t*d)^2 ≤ (t*(s+m))^2 := by
  have hts : t*s ≤ s := mul_le_of_le_one_left hs ht1
  have hh' := mul_le_mul_of_nonneg_left hh (sq_nonneg t)
  have hh'' := mul_le_mul_of_nonneg_right hts (sq_nonneg (t*d))
  nlinarith only [hh',hh'']

theorem priced_quad (d : ℝ) (hd : 0 ≤ d) (hc : d ≤ 27/50) :
    (49/50:ℝ)^2+(1+49/50)*d^2 ≤ (49/50+97/200*d)^2 := by
  nlinarith [mul_nonneg hd (sub_nonneg.mpr hc)]

theorem priced_scaled_tilt (t d : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hd : 0 ≤ d) (hc : d ≤ 27/50) :
    Real.sqrt ((t*(49/50))^2+(1+t*(49/50))*(t*d)^2)-t*(49/50) ≤
       (97/200)*t*d := by
  have h := scaled_quad (49/50) d (97/200*d) t (by norm_num) ht1 (priced_quad d hd hc)
  have h2 := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (by positivity)] at h2
  linarith

theorem incidence_exchange {α γ : Type*} (e : Finset α) (p : Finset γ)
    (w : α → ℝ) (a : α → γ → ℝ) :
    (∑ j ∈ p, ∑ i ∈ e, w i * a i j) =
      ∑ i ∈ e, w i * ∑ j ∈ p, a i j := by
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem adjoint_defect_sq (t : ℝ) :
    4*(1-t^2) ≤ 8*(1-t) := by nlinarith [sq_nonneg (1-t)]

#print axioms newton_exact
#print axioms compress_V
#print axioms scaled_quad
#print axioms priced_quad
#print axioms priced_scaled_tilt
#print axioms incidence_exchange
#print axioms adjoint_defect_sq

/-- At a held occurrence (e.g. a heavy edge) setting X = Y passes through
    both retained and remainder recursions, spending no marked slot. -/
theorem hold_occurrence (x : R) (xs : List (R × R)) (n : ℕ) :
    retained ((x,x)::xs) n = x * retained xs n ∧
    residual ((x,x)::xs) n = x * residual xs n := by
  cases n <;> simp [retained, residual]

theorem heavy_count (mass count cutoff length : ℝ) (hc : 0 < cutoff)
    (h1 : count*cutoff ≤ mass) (h2 : mass ≤ length) :
    count ≤ length/cutoff := (le_div_iff₀ hc).mpr (h1.trans h2)

theorem sublinear_rate_margin (l d : ℝ) (hd : d ≤ l/16) :
    -(l/2)+d ≤ -7*l/16 := by linarith

#print axioms hold_occurrence
#print axioms heavy_count
#print axioms sublinear_rate_margin
end D06Central119
