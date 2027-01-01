import ColumnWeights.Reserve

/-! Differentiate the full projected coefficient times its affine offset before changing the anchor. The one displacement price covers all allocations of derivatives to the two factors. -/
namespace XuGap.ColumnWeights
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open WindowJets (marked Prices RowsAt rowWeight gramWeight Bounds)
open WickJets (priced)
open LocalRows (tau tau_nn)
open SourceWeights (moment moment_nn)
open AxialCopies (center)
open PhysicalWindows (Coordinate distance)
open Sprint19 (Rows Windows)
open ActualSelectedGramWindowBinding851 (fullSelectedGram fullSelectedSource)
open Filter Topology
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N P l m : ℕ} [NeZero l] [NeZero m]
    {t D ρ σ B C T R : ℝ}
    {o : ActualNativeFaceSelectorBall851.Site m} {x : E}
    {F X : Type} [Fintype F] {V : E → Rows (Coordinate (l*m)) F}
    {a : F → Coordinate (l*m)} {J : F → Coordinate (l*m) → ℝ}
    {y z : Coordinate (l*m)}
    (q : Weighted N P o x t D V a J T)
    (p : Prices (distance l m (center l)) ρ a J R C) (hρ : 0 < ρ)
    (W : Windows X (Coordinate (l*m)))

omit [Fintype F] in
include q hρ in
theorem Weighted.force_term (i : F) (y : Coordinate (l*m)) :
    priced N x ((D+D)*tau P o (project y))
      (t*(rowWeight (distance l m (center l)) ρ a J i y * (moment ρ (P*N)*T)))
      (fun w => W.coeff (V w) i y * (V w).f i) := by
  have u := KernelJets.multiply (q.projected W i y).plain (q.source i)
  rw [← add_mul] at u
  have v := move_source hρ (add_nonneg q.rate q.rate) u y
  rw [(PhysicalWindows.geometry l m (center l)).symm y] at v
  unfold rowWeight
  convert v using 1
  ring

include q p hρ in
theorem Weighted.force (y : Coordinate (l*m)) :
    priced N x ((D+D)*tau P o (project y)) (t*(C*(moment ρ (P*N)*T)))
      (fun w => fullSelectedSource W (V w) y) := by
  have n := mul_nonneg (moment_nn hρ (P*N)) q.cost
  refine WindowJets.finite _ (fun i => q.force_term hρ W i y) q.pos.le
    (mul_nonneg (add_nonneg q.rate q.rate) tau_nn)
    (fun i => mul_nonneg (p.point i y) n) ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (p.col y) n

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.Weighted.force_term
#print axioms XuGap.ColumnWeights.Weighted.force
