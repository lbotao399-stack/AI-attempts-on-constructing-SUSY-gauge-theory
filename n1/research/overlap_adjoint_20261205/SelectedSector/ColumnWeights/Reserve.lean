import ColumnWeights.Applied

/-! Use half of the original exponential decay to move a derivative from the common row anchor to a column. The remaining half controls the summation over both endpoints. -/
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

theorem reserve {G I : Type} [Fintype G] [Fintype I] {d : G → G → ℝ}
    {b : I → G} {L : I → G → ℝ} (h : Prices d ρ b L R C) :
    Prices d (ρ/2) b (rowWeight d (ρ/2) b L) R C := by
  have split (i : I) (j : G) :
      rowWeight d (ρ/2) b (rowWeight d (ρ/2) b L) i j = rowWeight d ρ b L i j := by
    unfold rowWeight
    rw [mul_assoc,← Real.exp_add,show ρ/2*d (b i) j + ρ/2*d (b i) j = ρ*d (b i) j by ring]
  exact ⟨fun i j => mul_nonneg (h.nn i j) (Real.exp_nonneg _),h.hr,h.hc,
    fun i => by simpa only [split] using h.row i,fun j => by simpa only [split] using h.col j⟩

include hρ in
theorem moment_one (j : ℕ) : 1 ≤ moment ρ j := by
  simpa using SourceWeights.absorb hρ le_rfl j

omit [Fintype F] in
include q in
theorem Weighted.projected (i : F) (y : Coordinate (l*m)) :
    marked N x t (D*tau P o (project (a i))) (J i y)
      (fun w => W.coeff (V w) i y) := by
  by_cases h : y ∈ W.active
  · simpa only [Windows.coeff,if_pos h] using q.linear i y
  simp only [Windows.coeff,if_neg h]
  exact WindowJets.fixed 0 (by rw [norm_zero]; exact (q.linear i y).nn)
    q.pos.le (mul_nonneg q.rate tau_nn)

omit [Fintype F] in
include q hρ in
theorem Weighted.at_column (i : F) (y : Coordinate (l*m)) :
    marked N x t (D*tau P o (project y))
      (moment ρ (P*N)*rowWeight (distance l m (center l)) ρ a J i y)
      (fun w => W.coeff (V w) i y) := by
  have b := move_linear hρ q.rate q.pos.le (q.projected W i y) y
  rw [(PhysicalWindows.geometry l m (center l)).symm y, mul_assoc, mul_comm (Real.exp _)] at b
  exact b

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.reserve
#print axioms XuGap.ColumnWeights.moment_one
#print axioms XuGap.ColumnWeights.Weighted.projected
#print axioms XuGap.ColumnWeights.Weighted.at_column
