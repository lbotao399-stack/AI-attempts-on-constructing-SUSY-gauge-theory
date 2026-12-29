import XuGap.Sprint02Regeneration

/-!
A single cut in total read age. At the cut the projection of the full
state telescopes, with no sum over prior absolute read errors. The remaining
tail includes both future direct births and delayed reads of the past.
-/

noncomputable section
namespace XuGap.Sprint02.Transport
variable {X : ℕ → Type} {C : Type} [∀ n, NormedAddCommGroup (X n)] [NormedAddCommGroup C]
variable {T : Transport X C} {J : ∀ n, X (n+1)} {N : ℕ} {a b A r M : ℝ}

/-- For max (b*a) (b²) < r < 1 a constant multiple of the birth
amplitude satisfies both reserves. -/
structure Reserve (a b A r M : ℝ) : Prop where
  hr : 0 ≤ r
  hM : 0 ≤ M
  birth : b * a ≤ r
  delay : b^2 * M + b * A ≤ M * r
  store : b * A + M * r ≤ M

theorem reserve_exists (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b*a ≤ r)
    (hb2 : b^2 < r) (hr : r < 1) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ A : ℝ, 0 ≤ A → Reserve a b A r (k*A) := by
  let k := max (b / (r-b^2)) (b / (1-r))
  have hk : 0 ≤ k := le_trans (div_nonneg hb (sub_nonneg.mpr hb2.le)) (le_max_left _ _)
  have hk1 : b ≤ k * (r-b^2) := (div_le_iff₀ (sub_pos.mpr hb2)).mp (le_max_left _ _)
  have hk2 : b ≤ k * (1-r) := (div_le_iff₀ (sub_pos.mpr hr)).mp (le_max_right _ _)
  refine ⟨k, hk, fun A hA => ⟨(mul_nonneg hb ha).trans hba, mul_nonneg hk hA, hba, ?_, ?_⟩⟩
  · linarith only [mul_le_mul_of_nonneg_right hk1 hA]
  · linarith only [mul_le_mul_of_nonneg_right hk2 hA]

theorem debt_bound (h : T.Bounds J N a b A) (s : Reserve a b A r M)
    {n : ℕ} (hn : n ≤ N) : T.debt J b n ≤ M * r^n := by
  induction n with
  | zero => simpa [debt, remn, mixed] using s.hM
  | succ n ih =>
    calc
      _ ≤ b^2 * T.debt J b n + b * A * (b*a)^n :=
        (le_add_of_nonneg_left (norm_nonneg _)).trans (charge_step h hn)
      _ ≤ b^2 * (M * r^n) + b * A * r^n := add_le_add
        (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hn)) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg h.hb h.ha) s.birth _)
          (mul_nonneg h.hb h.hA))
      _ = (b^2 * M + b*A) * r^n := by ring
      _ ≤ M*r * r^n := mul_le_mul_of_nonneg_right s.delay (pow_nonneg s.hr _)
      _ = _ := by ring

theorem future_bound (h : T.Bounds J N a b A) (s : Reserve a b A r M)
    (hb : b ≤ 1) {j n : ℕ} (hj : j ≤ n) (hn : n ≤ N) :
    ‖T.bare J n - T.bare J j‖ + T.debt J b n + M*r^n ≤ T.debt J b j + M*r^j := by
  induction n, hj using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    have hq : 0 ≤ T.debt J b n := mul_nonneg (pow_nonneg h.hb _) (norm_nonneg _)
    have hsq : b^2 ≤ 1 := by simpa using pow_le_pow_left₀ h.hb hb 2
    have hpay := mul_le_mul_of_nonneg_right s.store (pow_nonneg s.hr n)
    have hfreq := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg h.hb h.ha) s.birth n) (mul_nonneg h.hb h.hA)
    have ht := norm_add_le (T.bare J (n+1) - T.bare J n) (T.bare J n - T.bare J j)
    rw [sub_add_sub_cancel] at ht
    rw [pow_succ]
    linarith only [ht, charge_step h hn, mul_le_mul_of_nonneg_right hsq hq, hfreq,
      hpay, ih (Nat.le_of_succ_le hn)]

theorem regeneration_tail (h : T.Bounds J N a b A) (s : Reserve a b A r M)
    (hb : b ≤ 1) {j : ℕ} (hj : j ≤ N) :
    ‖T.bare J N - T.bare J j‖ ≤ 2 * M * r^j := by
  have hq : 0 ≤ T.debt J b N := mul_nonneg (pow_nonneg h.hb _) (norm_nonneg _)
  linarith only [future_bound h s hb hj le_rfl, debt_bound h s hj, hq,
    mul_nonneg s.hM (pow_nonneg s.hr N)]

/-- Only the terminal reference array at the window cut must have
zero local reading. No equality of individual read increments is used. -/
theorem window_cut (h : T.Bounds J N a b A) (s : Reserve a b A r M)
    (hb : b ≤ 1) {j : ℕ} (hj : j ≤ N) (Y : X j)
    (hY : T.P j Y = 0) {B : ℝ} (hB : ∀ x, ‖T.P j x‖ ≤ B * ‖x‖) :
    ‖T.bare J N‖ ≤ b^j * (B * ‖T.mixed J j - Y‖) + 2 * M * r^j := by
  have hP := hB (T.mixed J j - Y)
  rw [map_sub, hY, sub_zero] at hP
  have hcut : ‖T.bare J j‖ ≤ b^j * (B * ‖T.mixed J j - Y‖) :=
    (back_bound h hj _).trans (mul_le_mul_of_nonneg_left hP (pow_nonneg h.hb _))
  have htri := norm_add_le (T.bare J N - T.bare J j) (T.bare J j)
  rw [sub_add_cancel] at htri
  linarith only [hcut, htri, regeneration_tail h s hb hj]

end XuGap.Sprint02.Transport

#print axioms XuGap.Sprint02.Transport.reserve_exists
#print axioms XuGap.Sprint02.Transport.debt_bound
#print axioms XuGap.Sprint02.Transport.future_bound
#print axioms XuGap.Sprint02.Transport.regeneration_tail
#print axioms XuGap.Sprint02.Transport.window_cut
