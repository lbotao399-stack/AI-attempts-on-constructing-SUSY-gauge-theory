import ColumnWeights.Force

/-! For each crossing row move the entire differentiated product once. A second exponential of nonnegative argument allows the same majorant at the opposite endpoint. -/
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
theorem Weighted.crossing (i : F) (y z : Coordinate (l*m)) :
    marked N x t ((D+D)*tau P o (project y))
      (moment ρ (P*N) * (rowWeight (distance l m (center l)) ρ a J i y *
        rowWeight (distance l m (center l)) ρ a J i z))
      (fun w => W.coeff (V w) i y * W.coeff (V w) i z) := by
  have u := (q.projected W i y).mul (q.projected W i z)
  rw [← add_mul] at u
  have d := add_nonneg q.rate q.rate
  have v := move_linear hρ d q.pos.le u y
  have g := PhysicalWindows.geometry l m (center l)
  rw [g.symm y] at v
  refine v.expand q.pos.le (mul_nonneg d tau_nn) le_rfl ?_
  have n := mul_nonneg (q.linear i y).nn (q.linear i z).nn
  have b := mul_nonneg (mul_nonneg (moment_nn hρ (P*N))
    (Real.exp_nonneg (ρ*distance l m (center l) (a i) y))) n
  refine (le_mul_of_one_le_right b
    (Real.one_le_exp (mul_nonneg hρ.le (g.nn (a i) z)))).trans_eq ?_
  unfold rowWeight
  ring

include q hρ in
theorem Weighted.gram (y z : Coordinate (l*m)) :
    marked N x t ((D+D)*tau P o (project y))
      (moment ρ (P*N) * gramWeight (rowWeight (distance l m (center l)) ρ a J) y z)
      (fun w => fullSelectedGram W (V w) y z) := by
  have u := WindowJets.total _ _ (fun i => q.crossing hρ W i y z)
  rw [← Finset.mul_sum] at u
  rw [gramWeight,mul_add]
  refine WindowJets.add u (WindowJets.fixed _ ?_ q.pos.le
    (mul_nonneg (add_nonneg q.rate q.rate) tau_nn))
  by_cases h : y = z
  · rw [if_pos h,mul_one]
    split
    · rw [norm_one]; exact moment_one hρ _
    rw [norm_zero]; exact moment_nn hρ _
  simp [h]

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.Weighted.crossing
#print axioms XuGap.ColumnWeights.Weighted.gram
