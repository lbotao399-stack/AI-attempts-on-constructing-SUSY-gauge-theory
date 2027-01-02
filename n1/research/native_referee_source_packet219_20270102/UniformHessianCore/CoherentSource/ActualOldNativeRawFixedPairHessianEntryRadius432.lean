import ActualOldNativeRawFixedPairHessian432
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
-- Finite coordinate projection is 1-Lipschitz in the sup metric.
theorem pairHessianEntryMetricBound432 (B C:PairRole432→PairRole432→ℝ)(p q:PairRole432):
    |B p q-C p q|≤dist B C:=by
  rw [dist_eq_norm]
  exact (norm_le_pi_norm ((B-C) p) q).trans (norm_le_pi_norm (B-C) p)
theorem pairHessianRadius432(η:ℝ)(hη:0<η):
    ∃r:ℝ,0<r∧∀A:PairBank432,∀z:PairFrame432,
      ‖A-(fun i j=>(1:Mat2) i j)‖<r→‖z‖<r→
      ∀p q,|pairHessianEntries432 A z p q-pairHessianEntries432 (fun i j=>(1:Mat2) i j) 0 p q|≤η:=by
  obtain ⟨r,hr,hc⟩:=pairHessianMetricRadius432 η hη
  refine ⟨r,hr,?_⟩
  intro A z hA hz p q
  let A0:PairBank432:=fun i j=>(1:Mat2) i j
  have hd:dist (A,z) (A0,0)<r:=by
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm,sub_zero,max_lt_iff]
    exact ⟨hA,hz⟩
  let B:PairRole432→PairRole432→ℝ:=pairHessianEntries432 A z
  let C:PairRole432→PairRole432→ℝ:=pairHessianEntries432 A0 0
  have hdist:dist B C<η:=hc (A,z) hd
  have hentry:|B p q-C p q|≤dist B C:=pairHessianEntryMetricBound432 B C p q
  exact hentry.trans hdist.le
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.pairHessianRadius432
