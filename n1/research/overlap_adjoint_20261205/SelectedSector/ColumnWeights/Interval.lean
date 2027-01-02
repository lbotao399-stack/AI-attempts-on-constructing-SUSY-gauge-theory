import ColumnWeights.Compression
import ColumnWeights.Precision

/-! The upper spectral estimate uses only the unshifted row and column sums. No displacement moment enters the spectral interval. -/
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

include q in
theorem Weighted.entry (y z : Coordinate (l*m)) :
    ‖fullSelectedGram W (V x) y z‖ ≤ gramWeight J y z := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact WindowJets.cost (f := fun w => W.coeff (V w) i y * W.coeff (V w) i z)
      ((q.projected W i y).mul (q.projected W i z)).plain
  by_cases e : y=z <;> simp [e]
  split <;> simp

include q p hρ in
theorem Weighted.upper :
    ((1+C*R) • (1 : Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ) -
      fullSelectedGram W (V x)).PosSemidef := by
  have g := PhysicalWindows.geometry l m (center l)
  have cap := WindowJets.dominated (A := fullSelectedGram W (V x)) g hρ.le
    (p.completed g hρ.le) (q.entry W)
  exact (ActualRowColQuadratic851.actualSymmetricRowColBounds _ _
    (ActualFullGramEnergy851.fullGramHermitian W (V x)) cap.1 cap.2).1

variable {μ : ℝ} (low : 0 < μ) (lt : μ < 1)
    (floor : (fullSelectedGram W (V x) -
      μ • (1 : Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)).PosSemidef)

include q p hρ low lt floor in
theorem Weighted.precision :
    Precision N x t (D+D) (fun z => tau P o (project z)) (distance l m (center l))
      (ρ/2) μ (1+C*R) (moment (ρ/2) (P*N)*(1+C*R)) (C*(moment ρ (P*N)*T))
      (fun w => fullSelectedGram W (V w)) (fun w => fullSelectedSource W (V w))
      (precisionPrice N P ρ a J) :=
  ⟨PhysicalWindows.geometry l m (center l),half_pos hρ,low,
    lt.trans_le (le_add_of_nonneg_right (mul_nonneg p.hc p.hr)),q.pos,q.small,
    add_nonneg q.rate q.rate,fun _ => LocalRows.tau_one,
    mul_nonneg p.hc (mul_nonneg (moment_nn hρ _) q.cost),floor,q.upper p hρ W,
    ⟨gramWeight J, (p.completed (PhysicalWindows.geometry l m (center l)) hρ.le).shrink
      (PhysicalWindows.geometry l m (center l)) (by linarith),q.entry W⟩,
    precision_bound p hρ N P, q.both hρ W,q.force p hρ W⟩

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.Weighted.entry
#print axioms XuGap.ColumnWeights.Weighted.upper
#print axioms XuGap.ColumnWeights.Weighted.precision
