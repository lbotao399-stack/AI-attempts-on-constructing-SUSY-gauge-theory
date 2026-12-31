import TrialShift.Suffix

/-! Admissibility of the shorter trial follows from the longer numerical bounds. This avoids querying an off-box extension. -/

noncomputable section

open Set Metric
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03FitBounds948
open XuGap.ActualU03TrajectoryPacket948 XuGap.ActualU03UniformFit948
open XuGap.ActualStationaryTrialHistory948

namespace TrialShift

variable {n : ℕ} {E : Type*}

theorem centered (Q : OriginalFit n) (U : TrialSource n E) (w : Trial n)
    (h : FittedCoupling.Matches Q U.delta) (hw : w ∈ box Q.c Q.R)
    (t : ℝ) (s : Fin (n+1)) :
    ‖w s - Q.c s‖ ≤ cost Q U t w + |t| + (Q.R s - Q.r 0)/4 := by
  have ht : ‖w s - push Q U t w s‖ ≤ cost Q U t w := by
    rw [norm_sub_rev]
    exact norm_le_pi_norm (push Q U t w - w) s
  have a : ‖∑ j ∈ Finset.range s.val, U.delta w j‖ ≤ (Q.R s - Q.r 0)/4 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans (Q.step s))
    intro j hj
    have b := (Finset.mem_range.mp hj).trans_le (Nat.le_of_lt_succ s.isLt)
    rw [← h j b w hw]
    apply Q.bound j b w
    intro u _
    have hp : 0 < Q.R u := Q.pos _
    exact (hw u).trans_lt (show Q.R u < 3 * Q.R u by linarith)
  have d : w s - Q.c s =
      w s - push Q U t w s + t + ∑ j ∈ Finset.range s.val, U.delta w j := by
    simp only [push, phi]
    ring
  rw [d]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht ?_)) a)
  simp

variable {K : ℕ}

theorem short_box (P : OriginalFit n) (Q : OriginalFit (n+K)) (U : TrialSource (n+K) E)
    (w : Trial (n+K)) (h : FittedCoupling.Matches Q U.delta) (hw : w ∈ box Q.c Q.R)
    (t : ℝ)
    (space : ∀ s, cost Q U t w + |t| + (Q.R (move K s) - Q.r 0)/4 +
        ‖Q.c (move K s) - P.c s‖ ≤ P.R s) :
    suffix K w ∈ box P.c P.R := by
  intro s
  have a := dist_triangle (w (move K s)) (Q.c (move K s)) (P.c s)
  simp only [dist_eq_norm] at a
  exact a.trans ((add_le_add (centered Q U w h hw t (move K s)) le_rfl).trans (space s))

theorem numerical_room (P : OriginalFit n) (Q : OriginalFit (n+K)) (U : TrialSource (n+K) E)
    (w : Trial (n+K)) (h : FittedCoupling.Matches Q U.delta) (hw : w ∈ box Q.c Q.R)
    (t : ℝ) (small : cost Q U t w + |t| ≤ P.r 0/4)
    (aligned : ∀ s, ‖Q.c (move K s) - P.c s‖ ≤ P.R s/4)
    (r : ∀ s, Q.R (move K s) ≤ 2*P.R s) :
    suffix K w ∈ box P.c P.R := by
  apply short_box P Q U w h hw t
  intro s
  have a : P.r 0 ≤ P.R s := P.mono 0 s.val (Nat.zero_le _)
  linarith [aligned s, r s, Q.pos 0]

end TrialShift

#print axioms TrialShift.centered
#print axioms TrialShift.short_box
#print axioms TrialShift.numerical_room
