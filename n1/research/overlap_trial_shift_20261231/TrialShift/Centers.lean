import TrialShift.Drift

/-! The common linear running cancels before charging the two signed stationary errors. -/

noncomputable section

open Set Metric
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03FitBounds948
open XuGap.ActualU03TrajectoryPacket948 XuGap.ActualU03UniformFit948
open XuGap.ActualStationaryTrialHistory948

namespace TrialShift

variable {n : ℕ} {E : Type*}

variable {K : ℕ}

/-- Compare stationary prefixes with a fixed real slope. -/
def tracks (P : OriginalFit n) (d e : ℝ) : Prop :=
  ∀ s : Fin (n+1), ‖(∑ j ∈ Finset.range s.val, P.m j) + (s.val:ℂ)*d‖ ≤ e

theorem centers_diff {P : OriginalFit n} {Q : OriginalFit (n+K)}
    {d e : ℝ} (same : P.x = Q.x) (p : tracks P d e) (q : tracks Q d e)
    (s : Fin (n+1)) :
    ‖P.c s - Q.c (move K s) + (K:ℂ)*d‖ ≤ 2*e := by
  have t := (norm_sub_le _ _).trans (add_le_add (q (move K s)) (p s))
  rw [show 2*e = e+e by ring]
  refine le_trans ?_ t
  apply le_of_eq
  congr 1
  simp only [OriginalFit.c, centers, same, move, Nat.cast_add]
  ring

theorem centers_fit {P : OriginalFit n} {Q : OriginalFit (n+K)}
    {d e : ℝ} (same : P.x = Q.x) (p : tracks P d e) (q : tracks Q d e)
    (hd : 0 ≤ d) (r : 2*e + K*d ≤ P.r 0/4)
    (s : Fin (n+1)) :
    ‖Q.c (move K s) - P.c s‖ ≤ P.R s/4 := by
  have a := centers_diff same p q s
  have m : ‖(K:ℂ)*d‖ = K*d := by simp [norm_mul, abs_of_nonneg hd]
  have b := norm_sub_le (P.c s - Q.c (move K s) + (K:ℂ)*d) ((K:ℂ)*d)
  rw [add_sub_cancel_right, m] at b
  rw [norm_sub_rev]
  have g : P.r 0 ≤ P.R s := P.mono _ s.val (Nat.zero_le _)
  linarith

def profile (x slope : ℝ) (i : ℕ) : ℝ :=
  (x + i*slope) / (1 + Real.log (x + i*slope))^30

theorem profile_move {x t : ℝ} (p : 1 ≤ x) (q : 0 ≤ t) (k : K*t ≤ x) (s : ℕ) :
    profile x t (K+s) ≤ 2 * profile x t s := by
  have hs : 1 ≤ x+s*t := by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) q]
  have a : x+s*t ≤ x+((K+s : ℕ):ℝ)*t := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) q]
  have b : x+((K+s : ℕ):ℝ)*t ≤ 2*(x+s*t) := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) q]
  have c := Real.log_le_log (by linarith : 0 < x+s*t) a
  have h : 0 < 1+Real.log (x+s*t) := by linarith [Real.log_nonneg hs]
  unfold profile
  rw [← mul_div_assoc]
  have m : 1 + Real.log (x+s*t) ≤ 1 + Real.log (x+((K+s : ℕ):ℝ)*t) := by linarith
  exact (div_le_div_of_nonneg_left (by linarith) (pow_pos h _) (pow_le_pow_left₀ h.le m 30)).trans
    (div_le_div_of_nonneg_right b (pow_pos h _).le)

end TrialShift

#print axioms TrialShift.centers_diff
#print axioms TrialShift.centers_fit
#print axioms TrialShift.profile_move
