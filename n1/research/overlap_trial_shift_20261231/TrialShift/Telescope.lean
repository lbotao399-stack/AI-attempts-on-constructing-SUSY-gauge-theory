import TrialShift.Link

/-! Local discrepancies of the physical increments, allowing a bounded change of scalar convention. -/

noncomputable section

open Set Metric
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03FitBounds948
open XuGap.ActualU03TrajectoryPacket948 XuGap.ActualU03UniformFit948
open XuGap.ActualStationaryTrialHistory948

namespace TrialShift

variable {n : ℕ} {E : Type*}

variable {G : Type*} (K : ℕ) (P : OriginalFit n) (T : TrialSource n E)
    (Q : OriginalFit (n+K)) (U : TrialSource (n+K) G) (w : Trial (n+K))

/-- The two stationary increments can differ. Charge only what remains after
subtracting their difference and a telescoping scalar correction. -/
def LocalCost (R : Fin (n+1) → E → G → Prop) (z : ℕ → ℂ) (e : ℕ → ℝ) : Prop :=
  ∀ j : Fin n, ∀ a b, R j.succ a b →
    ‖((T.reset j (w (move K j.succ)) a).Δ - P.m j) -
      ((U.reset (higher K j) (w (move K j.succ)) b).Δ - Q.m (K+j)) -
      (z (j.val+1) - z j.val)‖ ≤ e j

variable {R : Fin (n+1) → E → G → Prop} {z : ℕ → ℂ} {e : ℕ → ℝ}

theorem one_link (h : Propagates K T U w R) (a : LocalCost K P T Q U w R z e)
    (j : Fin n) :
    ‖gain P T (suffix K w) j - gain Q U w (K+j) - (z (j.val+1) - z j)‖ ≤ e j := by
  have b := a j _ _ (along K T U w h j.succ)
  have m : K + j.val = (higher K j).val := rfl
  unfold gain
  rw [level_delta, m, level_delta]
  simpa only [suffix, move_fine] using b

theorem accumulated (h : Propagates K T U w R) (a : LocalCost K P T Q U w R z e)
    (s : Fin (n+1)) :
    ‖mismatch K P T Q U w s - (z s - z 0)‖ ≤ ∑ j ∈ Finset.range s.val, e j := by
  rw [mismatch, ← Finset.sum_range_sub z s.val, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  have x := Finset.mem_range.mp hj
  exact one_link K P T Q U w h a ⟨j, by omega⟩

theorem prefix_cost (h : Propagates K T U w R) (a : LocalCost K P T Q U w R z e)
    {M : ℝ} (price : ∀ s : Fin (n+1), ‖z s - z 0‖ + ∑ j ∈ Finset.range s.val, e j ≤ M)
    (s : Fin (n+1)) : ‖mismatch K P T Q U w s‖ ≤ M := by
  have b := accumulated K P T Q U w h a s
  have c := norm_sub_norm_le (mismatch K P T Q U w s) (z s - z 0)
  linarith only [b,c,price s]

end TrialShift

#print axioms TrialShift.one_link
#print axioms TrialShift.accumulated
#print axioms TrialShift.prefix_cost
