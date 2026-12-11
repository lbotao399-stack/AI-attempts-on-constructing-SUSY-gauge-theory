import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace D06.R144WardBandpass

/-- Exact folded high-order stencil on the two physical arcs: normalize the
backward arc AFTER taking the difference. Exponents N-(2k+1)l are nonnegative. -/
theorem folded (x y : ℝ) (k : ℕ) :
    x*(1-x)^(2*k)+y*(x-1)^(2*k)=(x+y)*(1-x)^(2*k) := by
  have h : (x-1)^(2*k)=(1-x)^(2*k) := by
    rw [show x-1 = -(1-x) by ring, neg_pow]
    simp
  rw [h]; ring

theorem nonneg_kernel (u v x : ℝ) (hu : 0≤u) (hv : 0≤v) (k : ℕ) :
    0≤(u+v)*(1-x)^(2*k) := by
  rw [Nat.mul_comm 2 k, pow_mul]
  positivity

/-- At the chosen physical node, Bernoulli leaves at least half the signal. -/
theorem bernoulli_keep (x : ℝ) (k : ℕ) (_hx : 0≤x) (hx' : x≤1)
    (hk : (2*(k:ℝ))*x≤1/2) : 1/2 ≤ (1-x)^(2*k) := by
  have aux (n : ℕ) : 1-(n:ℝ)*x ≤ (1-x)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      push_cast
      calc
        _ ≤ (1-(n:ℝ)*x)*(1-x) := by nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n) (sq_nonneg x)]
        _ ≤ _ := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx')
  have h := aux (2*k)
  push_cast at h
  linarith

theorem predecessor (x u v : ℝ) (k : ℕ) (hx : 0≤x) (hx' : x≤1)
    (hu : 0≤u) (hv : 0≤v) (hu' : u≤x) (hv' : v≤x) :
    (1-x^2)^(2+2*k)*(u+v) ≤ 8*(1-x)^2*x := by
  have hb : 0≤1-x^2 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hx')]
  have hp : (1-x^2)^(2*k) ≤ 1 := pow_le_one₀ hb (by nlinarith [sq_nonneg x])
  have hf : (1+x)^2 ≤ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx') (show 0≤3+x by linarith)]
  rw [pow_add]
  calc
    _ ≤ ((1-x^2)^2*1)*(u+v) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (sq_nonneg _)) (add_nonneg hu hv)
    _ ≤ (1-x^2)^2*(2*x) := by simpa using mul_le_mul_of_nonneg_left (show u+v≤2*x by linarith) (sq_nonneg (1-x^2))
    _ = (2*x*(1-x)^2)*(1+x)^2 := by ring
    _ ≤ (2*x*(1-x)^2)*4 := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = _ := by ring

theorem comb_loss (s : ℝ) (k : ℕ) (hs : 0≤s) (hs' : s≤1/4) :
    s^(2*k) ≤ (1/4:ℝ)^(2*k) := pow_le_pow_left₀ hs hs' _

theorem wedge (energy A ℓinv K θ : ℝ) (hA : 0≤A) (hℓ : 0≤ℓinv)
    (hh : ℓinv ≤ K*θ) (hl : energy ≤ A*ℓinv^2) : energy ≤ A*K^2*θ^2 := by
  have hsq : ℓinv^2 ≤ (K*θ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0≤K*θ+ℓinv by linarith)]
  calc
    _ ≤ A*ℓinv^2 := hl
    _ ≤ A*(K*θ)^2 := mul_le_mul_of_nonneg_left hsq hA
    _ = _ := by ring

#print axioms folded
#print axioms nonneg_kernel
#print axioms bernoulli_keep
#print axioms predecessor
#print axioms comb_loss
#print axioms wedge
end D06.R144WardBandpass
