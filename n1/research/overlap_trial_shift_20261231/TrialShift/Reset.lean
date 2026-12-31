import TrialShift.Centers

/-! The only long comparison concerns the unfitted reset corrections on one sampled walk. -/

noncomputable section

open Set Metric
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03FitBounds948
open XuGap.ActualU03TrajectoryPacket948 XuGap.ActualU03UniformFit948
open XuGap.ActualStationaryTrialHistory948

namespace TrialShift

variable {n : ℕ} {E : Type*}

variable {G : Type*} (K : ℕ) (P : OriginalFit n) (T : TrialSource n E)
    (Q : OriginalFit (n+K)) (U : TrialSource (n+K) G) (w : Trial (n+K))

def resetDiff (K : ℕ) (T : TrialSource n E) (U : TrialSource (n+K) G)
    (w : Trial (n+K)) (s : Fin (n+1)) : ℂ :=
  ∑ j ∈ Finset.range s.val, (T.delta (suffix K w) j - U.delta w (K+j))

theorem diff_eq (d : ℝ) (s : Fin (n+1)) :
    diff K P T Q U w (2 * (K*d)) s =
      (P.c s - Q.c (move K s) + (K:ℂ)*d) -
      (∑ j ∈ Finset.range K, U.delta w j) + resetDiff K T U w s := by
  simp only [diff, mismatch, early, gain, resetDiff, OriginalFit.c, centers, move,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast, Finset.sum_range_add,
    Finset.sum_sub_distrib]
  ring

theorem first_cost (h : FittedCoupling.Matches Q U.delta)
    (hw : w ∈ box Q.c Q.R) :
    ‖∑ j ∈ Finset.range K, U.delta w j‖ ≤ ∑ j ∈ Finset.range K, Q.d j := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  have u : j < n+K := (Finset.mem_range.mp hj).trans_le (Nat.le_add_left _ _)
  rw [← h j u w hw]
  apply Q.bound j u w
  intro s _
  exact (hw s).trans_lt (show Q.R s < 3 * Q.R s by linarith [show 0 < Q.R s from Q.pos _])

theorem native_bound {d e B : ℝ} (same : P.x = Q.x)
    (p : tracks P d e) (q : tracks Q d e)
    (h : FittedCoupling.Matches Q U.delta) (hw : w ∈ box Q.c Q.R)
    {s : Fin (n+1)} (a : ‖resetDiff K T U w s‖ ≤ B) :
    ‖diff K P T Q U w (2 * (K*d)) s‖ ≤ 2*e + (∑ j ∈ Finset.range K, Q.d j) + B := by
  rw [diff_eq]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (centers_diff same p q s) (first_cost K Q U w h hw))) a)

end TrialShift

#print axioms TrialShift.diff_eq
#print axioms TrialShift.first_cost
#print axioms TrialShift.native_bound
