import MovingHeight

/-! The actual single-mass remainder of the tilted scalar expansion.
Multiplying the rooted inequality by the next scale leaves a
summable series. Only the divided common vacuum appears at the end. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

variable {L P m : ℝ} {N : ℕ} (w : ℕ → ℝ)

theorem force_one (hL : 2 ≤ L) (hP : 0 ≤ P) (hm : 0 < m) (r : ℕ)
    (h : w (r+1) ≤ w r / (2*L^2) + P * (m * L^r) / (L^r)^2)
    (hr : L^r * w r ≤ 2 * L * P * m) :
    L^(r+1) * w (r+1) ≤ 2 * L * P * m := by
  have h0 : 0 < L := by linarith
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg h0.le _)).trans ?_
  have he : L^(r+1) * (w r / (2*L^2) + P * (m * L^r) / (L^r)^2) =
      (L^r * w r)/(2*L) + L*P*m := by
    rw [pow_succ]
    field_simp
    ring
  rw [he]
  have ht : (L^r * w r)/(2*L) ≤ L*P*m := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hr, mul_nonneg (show 0 ≤ L-1 by linarith)
      (show 0 ≤ L*P*m by positivity)]
  linarith

theorem force_bound (hL : 2 ≤ L) (hP : 0 ≤ P) (hm : 0 < m)
    (h0 : w 0 ≤ 2 * L * P * m)
    (h : ∀ r < N, w (r+1) ≤ w r / (2*L^2) + P * (m * L^r) / (L^r)^2) :
    ∀ r ≤ N, L^r * w r ≤ 2 * L * P * m := by
  intro r hr
  induction r with
  | zero => simpa
  | succ r ih => exact force_one w hL hP hm r (h r hr) (ih (Nat.le_of_succ_le hr))

theorem force_sum (hL : 2 ≤ L) (hP : 0 ≤ P) (hm : 0 < m)
    (h0 : w 0 ≤ 2 * L * P * m)
    (h : ∀ r < N, w (r+1) ≤ w r / (2*L^2) + P * (m * L^r) / (L^r)^2) :
    ∑ r ∈ range (N+1), w r ≤ 4 * L * P * m := by
  have hl : 0 < L := by linarith
  let A := 4*L*P*m
  have ha : 0 ≤ A := by unfold A; positivity
  have hh (r : ℕ) (hr : r ∈ range (N+1)) :
      w r ≤ A/L^r - A/L^(r+1) := by
    have hu := force_bound w hL hP hm h0 h r (Nat.le_of_lt_succ (mem_range.mp hr))
    have hv := mul_le_mul_of_nonneg_left hu hl.le
    have he : 0 < L^r := by positivity
    rw [pow_succ,mul_comm (L^r),← div_div,← sub_div,le_div_iff₀ he,
      le_sub_comm,div_le_iff₀ hl]
    unfold A
    nlinarith only [hv,mul_nonneg (show 0 ≤ L-2 by linarith) (show 0 ≤ L*P*m by positivity)]
  refine (sum_le_sum hh).trans ?_
  rw [sum_range_sub',pow_zero,div_one]
  exact sub_le_self _ (by positivity)

theorem tilted_division {Z X Y C K : ℝ} (hm : 0 < m) (hZ : |Z-1| ≤ 1/2)
    (hX : 0 ≤ X)
    (hw : ∑ r ∈ range (N+1), w r ≤ K*m)
    (hY : Y ≤ C*m)
    (h : Z * (m * X) ≤ (∑ r ∈ range (N+1), w r) + Y) :
    X ≤ 2 * (K+C) := by
  have hz : 1/2 ≤ Z := by linarith [(abs_le.mp hZ).1]
  have he := mul_le_mul_of_nonneg_right hz (mul_nonneg hm.le hX)
  apply le_of_mul_le_mul_left _ hm
  linarith

#print axioms XuGap.MovingObserver.force_one
#print axioms XuGap.MovingObserver.force_bound
#print axioms XuGap.MovingObserver.force_sum
#print axioms XuGap.MovingObserver.tilted_division

end XuGap.MovingObserver
