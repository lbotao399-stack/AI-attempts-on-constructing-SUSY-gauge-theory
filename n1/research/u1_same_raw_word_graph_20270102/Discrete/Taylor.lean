import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-! Finite discrete Taylor inequalities for complex normalized word moments.
No infinite-volume or spectral premise enters these finite inequalities. -/
namespace U11Discrete
open scoped BigOperators

theorem slope_bound_local (f : ℕ → ℂ) (c : ℝ)
    (n : ℕ)
    (h : ∀ j : ℕ, j < n → ‖(f (j+2) - f (j+1)) - (f (j+1) - f j)‖ ≤ c) : ‖(f (n+1) - f n) - (f 1 - f 0)‖ ≤ (n : ℝ)*c := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ‖((f (n+2) - f (n+1)) - (f (n+1) - f n)) +
          ((f (n+1) - f n) - (f 1 - f 0))‖ := by
            congr 1
            ring
      _ ≤ ‖(f (n+2) - f (n+1)) - (f (n+1) - f n)‖ +
          ‖(f (n+1) - f n) - (f 1 - f 0)‖ := norm_add_le _ _
      _ ≤ c + (n : ℝ)*c := add_le_add (h n (Nat.lt_succ_self n)) (ih fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n)))
      _ = (n.succ : ℝ)*c := by push_cast; ring

theorem forward_taylor_local (f : ℕ → ℂ) (c : ℝ)
    (n : ℕ)
    (h : ∀ j : ℕ, j < n → ‖(f (j+2) - f (j+1)) - (f (j+1) - f j)‖ ≤ c) : ‖f n - f 0 - (n : ℂ)*(f 1 - f 0)‖ ≤
      (n : ℝ)*((n : ℝ)-1)/2*c := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ‖((f (n+1) - f n) - (f 1 - f 0)) +
          (f n - f 0 - (n : ℂ)*(f 1 - f 0))‖ := by
            congr 1
            push_cast
            ring
      _ ≤ ‖(f (n+1) - f n) - (f 1 - f 0)‖ +
          ‖f n - f 0 - (n : ℂ)*(f 1 - f 0)‖ := norm_add_le _ _
      _ ≤ (n : ℝ)*c + (n : ℝ)*((n : ℝ)-1)/2*c :=
          add_le_add (slope_bound_local f c n (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n))))
            (ih fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n)))
      _ = (n.succ : ℝ)*((n.succ : ℝ)-1)/2*c := by push_cast; ring

theorem slope_bound (f : ℕ → ℂ) (c : ℝ)
    (h : ∀ n : ℕ, ‖(f (n+2) - f (n+1)) - (f (n+1) - f n)‖ ≤ c)
    (n : ℕ) : ‖(f (n+1) - f n) - (f 1 - f 0)‖ ≤ (n : ℝ)*c := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ‖((f (n+2) - f (n+1)) - (f (n+1) - f n)) +
          ((f (n+1) - f n) - (f 1 - f 0))‖ := by
            congr 1
            ring
      _ ≤ ‖(f (n+2) - f (n+1)) - (f (n+1) - f n)‖ +
          ‖(f (n+1) - f n) - (f 1 - f 0)‖ := norm_add_le _ _
      _ ≤ c + (n : ℝ)*c := add_le_add (h n) ih
      _ = (n.succ : ℝ)*c := by push_cast; ring

theorem forward_taylor (f : ℕ → ℂ) (c : ℝ)
    (h : ∀ n : ℕ, ‖(f (n+2) - f (n+1)) - (f (n+1) - f n)‖ ≤ c)
    (n : ℕ) : ‖f n - f 0 - (n : ℂ)*(f 1 - f 0)‖ ≤
      (n : ℝ)*((n : ℝ)-1)/2*c := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ‖((f (n+1) - f n) - (f 1 - f 0)) +
          (f n - f 0 - (n : ℂ)*(f 1 - f 0))‖ := by
            congr 1
            push_cast
            ring
      _ ≤ ‖(f (n+1) - f n) - (f 1 - f 0)‖ +
          ‖f n - f 0 - (n : ℂ)*(f 1 - f 0)‖ := norm_add_le _ _
      _ ≤ (n : ℝ)*c + (n : ℝ)*((n : ℝ)-1)/2*c :=
          add_le_add (slope_bound f c h n) ih
      _ = (n.succ : ℝ)*((n.succ : ℝ)-1)/2*c := by push_cast; ring

theorem two_sided (f : ℤ → ℂ) (c : ℝ)
    (h : ∀ k : ℤ, ‖(f (k+1) - f k) - (f k - f (k-1))‖ ≤ c)
    (n : ℕ) :
    (‖f n - f 0 - (n : ℂ)*(f 1 - f 0)‖ ≤ (n : ℝ)*((n : ℝ)-1)/2*c) ∧
    (‖f (-(n : ℤ)) - f 0 + (n : ℂ)*(f 1 - f 0)‖ ≤
      (n : ℝ)*((n : ℝ)+1)/2*c) := by
  let g : ℕ → ℂ := fun m => f (m : ℤ)
  let r : ℕ → ℂ := fun m => f (-(m : ℤ))
  have hg (m : ℕ) : ‖(g (m+2) - g (m+1)) - (g (m+1) - g m)‖ ≤ c := by
    have hm := h ((m : ℤ)+1)
    simpa [g, add_assoc] using hm
  have hr (m : ℕ) : ‖(r (m+2) - r (m+1)) - (r (m+1) - r m)‖ ≤ c := by
    have hm := h (-(m : ℤ)-1)
    have he : (r (m+2) - r (m+1)) - (r (m+1) - r m) =
        (f ((-(m : ℤ)-1)+1) - f (-(m : ℤ)-1)) -
          (f (-(m : ℤ)-1) - f ((-(m : ℤ)-1)-1)) := by
      dsimp [r]
      rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by omega,
        show -(m : ℤ) - 1 - 1 = -((m : ℤ)+2) by omega,
        show -(m : ℤ) - 1 = -((m : ℤ)+1) by omega]
      ring
    rw [he]
    exact hm
  constructor
  · simpa [g] using forward_taylor g c hg n
  · have hv : ‖r 1 - r 0 + (f 1 - f 0)‖ ≤ c := by
      have he : r 1 - r 0 + (f 1 - f 0) =
          (f (0+1) - f 0) - (f 0 - f (0-1)) := by
        simp [r]
        ring
      rw [he]
      exact h 0
    calc
      _ = ‖(r n - r 0 - (n : ℂ)*(r 1 - r 0)) +
            (n : ℂ)*(r 1 - r 0 + (f 1 - f 0))‖ := by
        congr 1
        simp [r]
        ring
      _ ≤ ‖r n - r 0 - (n : ℂ)*(r 1 - r 0)‖ +
          ‖(n : ℂ)*(r 1 - r 0 + (f 1 - f 0))‖ := norm_add_le _ _
      _ ≤ (n : ℝ)*((n : ℝ)-1)/2*c + (n : ℝ)*c := by
        apply add_le_add (forward_taylor r c hr n)
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n)
      _ = (n : ℝ)*((n : ℝ)+1)/2*c := by ring

theorem two_sided_local (f : ℤ → ℂ) (c : ℝ)
    (n : ℕ)
    (h : ∀ k : ℤ, -(n : ℤ) ≤ k → k ≤ (n : ℤ) →
      ‖(f (k+1) - f k) - (f k - f (k-1))‖ ≤ c) :
    (‖f n - f 0 - (n : ℂ)*(f 1 - f 0)‖ ≤ (n : ℝ)*((n : ℝ)-1)/2*c) ∧
    (‖f (-(n : ℤ)) - f 0 + (n : ℂ)*(f 1 - f 0)‖ ≤
      (n : ℝ)*((n : ℝ)+1)/2*c) := by
  let g : ℕ → ℂ := fun m => f (m : ℤ)
  let r : ℕ → ℂ := fun m => f (-(m : ℤ))
  have hg (m : ℕ) (hmn : m < n) : ‖(g (m+2) - g (m+1)) - (g (m+1) - g m)‖ ≤ c := by
    have hm := h ((m : ℤ)+1) (by omega) (by omega)
    simpa [g, add_assoc] using hm
  have hr (m : ℕ) (hmn : m < n) : ‖(r (m+2) - r (m+1)) - (r (m+1) - r m)‖ ≤ c := by
    have hm := h (-(m : ℤ)-1) (by omega) (by omega)
    have he : (r (m+2) - r (m+1)) - (r (m+1) - r m) =
        (f ((-(m : ℤ)-1)+1) - f (-(m : ℤ)-1)) -
          (f (-(m : ℤ)-1) - f ((-(m : ℤ)-1)-1)) := by
      dsimp [r]
      rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by omega,
        show -(m : ℤ) - 1 - 1 = -((m : ℤ)+2) by omega,
        show -(m : ℤ) - 1 = -((m : ℤ)+1) by omega]
      ring
    rw [he]
    exact hm
  constructor
  · simpa [g] using forward_taylor_local g c n hg
  · have hv : ‖r 1 - r 0 + (f 1 - f 0)‖ ≤ c := by
      have he : r 1 - r 0 + (f 1 - f 0) =
          (f (0+1) - f 0) - (f 0 - f (0-1)) := by
        simp [r]
        ring
      rw [he]
      exact h 0 (by omega) (by omega)
    calc
      _ = ‖(r n - r 0 - (n : ℂ)*(r 1 - r 0)) +
            (n : ℂ)*(r 1 - r 0 + (f 1 - f 0))‖ := by
        congr 1
        simp [r]
        ring
      _ ≤ ‖r n - r 0 - (n : ℂ)*(r 1 - r 0)‖ +
          ‖(n : ℂ)*(r 1 - r 0 + (f 1 - f 0))‖ := norm_add_le _ _
      _ ≤ (n : ℝ)*((n : ℝ)-1)/2*c + (n : ℝ)*c := by
        apply add_le_add (forward_taylor_local r c n hr)
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n)
      _ = (n : ℝ)*((n : ℝ)+1)/2*c := by ring

theorem grid_bound (f : ℤ → ℂ) (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (k : ℤ) (h : ∀ j : ℤ, -(k.natAbs : ℤ) ≤ j → j ≤ (k.natAbs : ℤ) →
      ‖(f (j+1) - f j) - (f j - f (j-1))‖ ≤ c*a^2) :
    ‖f k - f 0 - (k : ℂ)*(f 1 - f 0)‖ ≤
      c/2 * (((k : ℝ)*a)^2 + |(k : ℝ)*a| *a) := by
  cases k with
  | ofNat n =>
    have hh := (two_sided_local f (c*a^2) n (fun j hj hj' => h j (by simpa using hj) (by simpa using hj'))).1
    change ‖f (n : ℤ) - f 0 - ((n : ℤ) : ℂ)*(f 1 - f 0)‖ ≤ _
    change ‖f (n : ℤ) - f 0 - (n : ℂ)*(f 1 - f 0)‖ ≤
      c/2 * (((n : ℝ)*a)^2 + |(n : ℝ)*a| *a)
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) ha)]
    refine hh.trans ?_
    have hn : 0 ≤ (n : ℝ)*c*a^2 := by positivity
    nlinarith
  | negSucc n =>
    let m : ℕ := n+1
    have hh := (two_sided_local f (c*a^2) m (fun j hj hj' => h j (by simpa [m] using hj) (by simpa [m] using hj'))).2
    have hk : Int.negSucc n = -(m : ℤ) := by dsimp [m]; omega
    rw [hk]
    push_cast
    rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) ha)]
    rw [neg_mul, sub_neg_eq_add]
    exact hh.trans_eq (by ring)

open Filter Topology in
theorem grid_limit (a : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (ha : ∀ n, 0 < a n) (ha0 : Tendsto a atTop (𝓝 0))
    (f : ℕ → ℤ → ℂ)
    (k : ℕ → ℤ)
    (h : ∀ᶠ n in atTop, ∀ j, -((k n).natAbs : ℤ) ≤ j → j ≤ ((k n).natAbs : ℤ) →
      ‖(f n (j+1) - f n j) - (f n j - f n (j-1))‖ ≤ c*(a n)^2)
    (t : ℝ)
    (ht : Tendsto (fun n => (k n : ℝ)*a n) atTop (𝓝 t))
    (d fzero ft : ℂ)
    (hd : Tendsto (fun n => (f n 1 - f n 0)/(a n : ℂ)) atTop (𝓝 d))
    (hz : Tendsto (fun n => f n 0) atTop (𝓝 fzero))
    (hf : Tendsto (fun n => f n (k n)) atTop (𝓝 ft)) :
    ‖ft - fzero - (t : ℂ)*d‖ ≤ c*t^2/2 := by
  have htc : Tendsto (fun n => ((((k n : ℝ)*a n) : ℝ) : ℂ)) atTop (𝓝 (t : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  have hL := ((hf.sub hz).sub (htc.mul hd)).norm
  have hR : Tendsto (fun n => c/2 * (((k n : ℝ)*a n)^2 + |(k n : ℝ)*a n| *a n))
      atTop (𝓝 (c*t^2/2)) := by
    have hh := ((ht.pow 2).add (ht.abs.mul ha0)).const_mul (c/2)
    rw [show c*t^2/2 = c/2*t^2 by ring]
    simpa only [mul_zero, add_zero] using hh
  apply le_of_tendsto_of_tendsto hL hR
  filter_upwards [h] with n hn
  have hnonzero : (a n : ℂ) ≠ 0 := by exact_mod_cast (ha n).ne'
  have he : (((k n : ℝ)*a n : ℝ) : ℂ) * ((f n 1 - f n 0)/(a n : ℂ)) =
      (k n : ℂ)*(f n 1 - f n 0) := by
    push_cast
    field_simp
  change ‖f n (k n) - f n 0 -
    (((k n : ℝ)*a n : ℝ) : ℂ)*((f n 1 - f n 0)/(a n : ℂ))‖ ≤ _
  rw [he]
  exact grid_bound (f n) (a n) c (ha n).le hc (k n) hn

open Filter Topology in
theorem derivative_from_bound (F : ℝ → ℂ) (d : ℂ) (c : ℝ) (_hc : 0 ≤ c)
    (h : ∀ᶠ t in 𝓝 0, ‖F t - F 0 - (t : ℂ)*d‖ ≤ c*t^2/2) :
    HasDerivAt F d 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ => c/2*|t|) (𝓝[≠] 0) (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 |(0 : ℝ)|) :=
      continuous_abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hh.const_mul (c/2)
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
  have hne : t ≠ 0 := ht0
  have hnc : (t : ℂ) ≠ 0 := by exact_mod_cast hne
  have hp : 0 < |t| := abs_pos.mpr hne
  change ‖t⁻¹ • (F (0+t) - F 0) - d‖ ≤ c/2*|t|
  rw [zero_add]
  have he : t⁻¹ • (F t - F 0) - d =
      (t : ℂ)⁻¹ * (F t - F 0 - (t : ℂ)*d) := by
    rw [Complex.real_smul, Complex.ofReal_inv]
    field_simp
  rw [he, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ hp).2
  calc
    _ ≤ c*t^2/2 := ht
    _ = c/2*|t| *|t| := by rw [mul_assoc, ← pow_two, sq_abs]; ring

open Filter Topology in
theorem derivative_from_grid (a : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (ha : ∀ n, 0 < a n) (ha0 : Tendsto a atTop (𝓝 0))
    (f : ℕ → ℤ → ℂ) (F : ℝ → ℂ) (d : ℂ)
    (hd : Tendsto (fun n => (f n 1 - f n 0)/(a n : ℂ)) atTop (𝓝 d))
    (hz : Tendsto (fun n => f n 0) atTop (𝓝 (F 0)))
    (hgrid : ∀ᶠ t in 𝓝 0, ∃ k : ℕ → ℤ,
      Tendsto (fun n => (k n : ℝ)*a n) atTop (𝓝 t) ∧
      Tendsto (fun n => f n (k n)) atTop (𝓝 (F t)) ∧
      (∀ᶠ n in atTop, ∀ j, -((k n).natAbs : ℤ) ≤ j → j ≤ ((k n).natAbs : ℤ) →
        ‖(f n (j+1) - f n j) - (f n j - f n (j-1))‖ ≤ c*(a n)^2)) :
    HasDerivAt F d 0 := by
  apply derivative_from_bound F d c hc
  filter_upwards [hgrid] with t ht
  obtain ⟨k,hkt,hft,h⟩ := ht
  exact grid_limit a c hc ha ha0 f k h t hkt d (F 0) (F t) hd hz hft

/-! The ordered physical-period stage: do not collapse the cutoff and volume limits. -/
open Filter Topology in
theorem ordered_period_derivative (W : ℕ → ℝ → ℂ) (F : ℝ → ℂ)
    (d₀ : ℕ → ℂ) (d : ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hd : Tendsto d₀ atTop (𝓝 d))
    (hzero : Tendsto (fun n => W n 0) atTop (𝓝 (F 0)))
    (h : ∀ᶠ t in 𝓝 0,
      Tendsto (fun n => W n t) atTop (𝓝 (F t)) ∧
      (∀ᶠ n in atTop, ‖W n t - W n 0 - (t : ℂ)*d₀ n‖ ≤ c*t^2/2)) :
    HasDerivAt F d 0 := by
  apply derivative_from_bound F d c hc
  filter_upwards [h] with t ht
  have hl := ((ht.1.sub hzero).sub (hd.const_mul (t : ℂ))).norm
  exact le_of_tendsto_of_tendsto hl tendsto_const_nhds ht.2

#print axioms U11Discrete.slope_bound_local
#print axioms U11Discrete.forward_taylor_local
#print axioms U11Discrete.two_sided_local
#print axioms U11Discrete.slope_bound
#print axioms U11Discrete.forward_taylor
#print axioms U11Discrete.two_sided
#print axioms U11Discrete.grid_bound
#print axioms U11Discrete.grid_limit
#print axioms U11Discrete.derivative_from_bound
#print axioms U11Discrete.derivative_from_grid
#print axioms U11Discrete.ordered_period_derivative
end U11Discrete
