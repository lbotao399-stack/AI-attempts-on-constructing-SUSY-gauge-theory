import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace D06R121TiltReview

/-- Weighted first n characters; f n is the *unnormalized* spin (n-1)/2 character. -/
def charSum (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => charSum f n + (n+1 : ℕ) * f (n+1)

theorem numerator (x : ℝ) (f : ℕ → ℝ) (h0 : f 0 = 0)
    (hr : ∀ n, f (n+2) = 2*x*f (n+1)-f n) (n : ℕ) :
    2*(1-x)*charSum f n = ((n:ℝ)+1)*f n - n*f (n+1) := by
  induction n with
  | zero => simp [charSum,h0]
  | succ n ih =>
    rw [charSum, mul_add, ih, hr n]
    push_cast
    ring

theorem square_sum (n : ℕ) :
    6*charSum (fun k : ℕ => (k:ℝ)) n = (n:ℝ)*(n+1)*(2*n+1) := by
  induction n with
  | zero => simp [charSum]
  | succ n ih =>
    rw [charSum, mul_add, ih]
    push_cast
    ring

theorem char_prefix (f : ℕ → ℝ) (hb : ∀ k, |f k| ≤ (k:ℝ)) (n : ℕ) :
    |charSum f n| ≤ charSum (fun k : ℕ => (k:ℝ)) n := by
  induction n with
  | zero => simp [charSum]
  | succ n ih =>
    rw [charSum, charSum]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ (↑(n+1):ℝ) from Nat.cast_nonneg _)]
    exact add_le_add ih (mul_le_mul_of_nonneg_left (hb (n+1)) (Nat.cast_nonneg _))

theorem adjacent (x : ℝ) (hx : x ≤ 1) (f : ℕ → ℝ) (h0 : f 0 = 0)
    (hr : ∀ n, f (n+2) = 2*x*f (n+1)-f n) (hb : ∀ k, |f k| ≤ (k:ℝ))
    (n : ℕ) (hn : 0 < n) :
    |f n/(n:ℝ) - f (n+1)/((n:ℝ)+1)| ≤ (2*(n:ℝ)+1)*(1-x)/3 := by
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)*((n:ℝ)+1) := by positivity
  have h := numerator x f h0 hr n
  have hs := square_sum n
  have he : f n/(n:ℝ) - f (n+1)/((n:ℝ)+1) =
      (2*(1-x)*charSum f n)/((n:ℝ)*((n:ℝ)+1)) := by
    rw [h]; field_simp
  rw [he, abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_mul,
    abs_of_nonneg (show 0 ≤ 2*(1-x) by linarith)]
  calc
    2*(1-x)*|charSum f n| ≤ 2*(1-x)*charSum (fun k : ℕ => (k:ℝ)) n :=
      mul_le_mul_of_nonneg_left (char_prefix f hb n) (by linarith)
    _ = (2*(n:ℝ)+1)*(1-x)/3*((n:ℝ)*((n:ℝ)+1)) := by
      linear_combination (1-x)/3*hs

theorem all_gaps (g : ℕ → ℝ) (c : ℝ)
    (hadj : ∀ n : ℕ, 0 < n → |g n - g (n+1)| ≤ (2*(n:ℝ)+1)*c)
    (n d : ℕ) (hn : 0 < n) :
    |g n - g (n+d)| ≤ (((n:ℝ)+(d:ℝ))^2 - (n:ℝ)^2)*c := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hj := hadj (n+d) (by omega)
    push_cast at hj ⊢
    calc
      |g n - g (n+(d+1))| ≤ |g n-g (n+d)| + |g (n+d)-g (n+d+1)| := by
        simpa [Nat.add_assoc] using abs_sub_le (g n) (g (n+d)) (g (n+d+1))
      _ ≤ _ := by linarith [add_le_add ih hj]

/-- Rational receipts for the optional sharper original mid-point supplier. -/
theorem sharpen_sine :
    let v : ℝ := 27/25
    (22/25:ℝ) < v-v^3/6+v^5/120-v^7/5040 := by norm_num

theorem sharpen_root : (474/1000:ℝ)^2 < 1-(22/25:ℝ)^2 := by norm_num

theorem sharpen_laplace :
    let q : ℝ := 22/25
    let t : ℝ := 1-q^2
    (3-2*q^2)*(1+2*(27/25)/3)/(t*(474/1000))+2*q/(3*t) < 26 := by norm_num

theorem sharpen_beta_window :
    (20:ℝ)/(9*2800) < (29/1000:ℝ)^2 ∧
    4*(16/100/2+(26/3)*(29/1000))/(95/100) < (14/10:ℝ) := by norm_num

theorem sharpen_prices (D d : ℝ) (hd : 0 ≤ d) (hl : d ≤ D) :
    let A : ℝ := 26/3
    D^2+4*A*D*d+(3/10)*(4/(95/100))^2*(D/2+A*d)^2 ≤
    (234/100)*D^2+481*D*d := by
  dsimp
  nlinarith [mul_nonneg hd (sub_nonneg.mpr hl), sq_nonneg D,
    mul_nonneg (le_trans hd hl) hd]

theorem sharpen_slack :
    (234/100:ℝ)*(60/100)/(4*(27/100)*(39/10))+481/(2800*(27/100)) < 97/100 := by
  norm_num

#print axioms sharpen_sine
#print axioms sharpen_root
#print axioms sharpen_laplace
#print axioms sharpen_beta_window
#print axioms sharpen_prices
#print axioms sharpen_slack
#print axioms numerator
#print axioms square_sum
#print axioms char_prefix
#print axioms adjacent
#print axioms all_gaps
end D06R121TiltReview
