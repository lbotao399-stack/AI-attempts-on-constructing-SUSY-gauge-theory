import TrialShift.Suffix

/-! Only the last real discrepancy has the large coefficient. The longest prefix can be much larger. -/

noncomputable section

open Set Metric
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03FitBounds948
open XuGap.ActualU03TrajectoryPacket948 XuGap.ActualU03UniformFit948
open XuGap.ActualStationaryTrialHistory948

namespace TrialShift

variable {n : ℕ} {E : Type*}

def diff (K : ℕ) (P : OriginalFit n) (T : TrialSource n E)
    {G : Type*} (Q : OriginalFit (n+K)) (U : TrialSource (n+K) G)
    (w : Trial (n+K)) (C : ℝ) (s : Fin (n+1)) : ℂ :=
  P.x - Q.x + (C:ℂ)/2 - early Q U w K + mismatch K P T Q U w s

variable {G : Type*} (K : ℕ) (P : OriginalFit n) (T : TrialSource n E)
    (Q : OriginalFit (n+K)) (U : TrialSource (n+K) G)
    (w : Trial (n+K)) (l h C : ℝ)

theorem last_diff :
    top (push P T (target l h C) (suffix K w)) - top (push Q U (mid l h) w) =
      (diff K P T Q U w C (Fin.last n)).re := by
  simp only [top, diff, ← compare_walks K P T Q U w _ l h C, move_top, Complex.sub_re]

theorem residual_diff {B : ℝ} (hb : ∀ s, ‖diff K P T Q U w C s‖ ≤ B) :
    cost P T (target l h C) (suffix K w) ≤ B + cost Q U (mid l h) w := by
  have b0 := (norm_nonneg _).trans (hb 0)
  apply (pi_norm_le_iff_of_nonneg (add_nonneg b0 (norm_nonneg _))).mpr
  intro s
  have a := hb s
  rw [diff, ← compare_walks K P T Q U w s l h C] at a
  have b := norm_le_pi_norm (push Q U (mid l h) w - w) (move K s)
  simp only [Pi.sub_apply] at b ⊢
  have c := dist_triangle (push P T (target l h C) (suffix K w) s)
    (push Q U (mid l h) w (move K s)) (w (move K s))
  simp only [dist_eq_norm] at c
  exact c.trans (add_le_add a b)

theorem signed {B : ℝ} (hb : ∀ s, ‖diff K P T Q U w C s‖ ≤ B)
    (ok : 399 * |(diff K P T Q U w C (Fin.last n)).re| +
      B + 2 * cost Q U (mid l h) w + (h-l) ≤ 200*C) :
    passes l h C P T (suffix K w) Q U w := by
  unfold passes budget
  rw [last_diff]
  linarith only [residual_diff K P T Q U w l h C hb, ok]

theorem uniform {B : ℝ} (hb : ∀ s, ‖diff K P T Q U w C s‖ ≤ B)
    (ok : 400*B + 2 * cost Q U (mid l h) w + (h-l) ≤ 200*C) :
    passes l h C P T (suffix K w) Q U w := by
  apply signed K P T Q U w l h C hb
  have d := (Complex.abs_re_le_norm _).trans (hb (Fin.last n))
  linarith

end TrialShift

#print axioms TrialShift.last_diff
#print axioms TrialShift.residual_diff
#print axioms TrialShift.signed
#print axioms TrialShift.uniform
