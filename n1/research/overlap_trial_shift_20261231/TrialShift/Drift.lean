import TrialShift.Charge
import TrialShift.Domain

/-! Pay the extra K steps from the stationary signed sum and only the K original local prices. -/

noncomputable section

open Set Metric
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03FitBounds948
open XuGap.ActualU03TrajectoryPacket948 XuGap.ActualU03UniformFit948
open XuGap.ActualStationaryTrialHistory948

namespace TrialShift

variable {n : ℕ} {E : Type*}

variable {G : Type*} (K : ℕ) (P : OriginalFit n) (T : TrialSource n E)
    (Q : OriginalFit (n+K)) (U : TrialSource (n+K) G)
    (w : Trial (n+K)) (C : ℝ)

def drift : ℝ :=
  ‖P.x - Q.x + (C:ℂ)/2 + ∑ j ∈ Finset.range K, Q.m j‖ +
    ∑ j ∈ Finset.range K, Q.d j

theorem early_price (h : FittedCoupling.Matches Q U.delta)
    (hw : w ∈ box Q.c Q.R) :
    ‖P.x - Q.x + (C:ℂ)/2 - early Q U w K‖ ≤ drift K P Q C := by
  have a : ‖∑ j ∈ Finset.range K, U.delta w j‖ ≤ ∑ j ∈ Finset.range K, Q.d j := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro j hj
    have u : j < n+K := (Finset.mem_range.mp hj).trans_le (Nat.le_add_left _ _)
    rw [← h j u w hw]
    apply Q.bound j u w
    intro s _
    exact (hw s).trans_lt (show Q.R s < 3 * Q.R s by linarith [show 0 < Q.R s from Q.pos _])
  unfold drift
  simp only [early,gain,Finset.sum_sub_distrib]
  have a1 (x y z : ℂ) : x - (y - z) = x + z - y := by ring
  rw [a1]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl a)

theorem walk_budget {M : ℝ} (h : FittedCoupling.Matches Q U.delta)
    (hw : w ∈ box Q.c Q.R) (e : ∀ s, ‖mismatch K P T Q U w s‖ ≤ M) (s : Fin (n+1)) :
    ‖diff K P T Q U w C s‖ ≤ drift K P Q C + M :=
  (norm_add_le _ _).trans (add_le_add (early_price K P Q U w C h hw) (e s))

theorem passes_strip {M l : ℝ} (h : FittedCoupling.Matches Q U.delta)
    (hw : w ∈ box Q.c Q.R) (e : ∀ s, ‖mismatch K P T Q U w s‖ ≤ M)
    (k : 200 * (drift K P Q C + M) + cost Q U (mid l (l+4*C)) w ≤ 98*C) :
    passes l (l+4*C) C P T (suffix K w) Q U w := by
  apply uniform K P T Q U w _ _ C (walk_budget K P T Q U w C h hw e)
  linarith

end TrialShift

#print axioms TrialShift.early_price
#print axioms TrialShift.walk_budget
#print axioms TrialShift.passes_strip
