import ColumnWeights.Crossing

/-! One exponential majorant works at both endpoints, for every choice of active coordinates and every direction origin. The factor multiplying the identity bounds its fixed value only. -/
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

def precisionPrice (N P : ℕ) (ρ : ℝ) (a : F → Coordinate (l*m))
    (J : F → Coordinate (l*m) → ℝ) :=
  moment (ρ/2) (P*N) • gramWeight (rowWeight (distance l m (center l)) (ρ/2) a J)

include p hρ in
theorem precision_bound (N P : ℕ) :
    Bounds (distance l m (center l)) (ρ/2) (precisionPrice N P ρ a J)
      (moment (ρ/2) (P*N) * (1+C*R)) :=
  ((reserve p).completed (PhysicalWindows.geometry l m (center l)) (half_pos hρ).le).scale
    (moment_nn (half_pos hρ) _)

include q hρ in
theorem Weighted.both (y z : Coordinate (l*m)) :
    marked N x t ((D+D)*tau P o (project y)) (precisionPrice N P ρ a J y z)
      (fun w => fullSelectedGram W (V w) y z) ∧
    marked N x t ((D+D)*tau P o (project y)) (precisionPrice N P ρ a J z y)
      (fun w => fullSelectedGram W (V w) z y) := by
  have u := q.gram (half_pos hρ) W y z
  refine ⟨u,?_⟩
  have e (w : E) : fullSelectedGram W (V w) z y = fullSelectedGram W (V w) y z := by
    simpa only [Matrix.conjTranspose_apply,star_trivial] using
      congrFun (congrFun (ActualFullGramEnergy851.fullGramHermitian W (V w)) y) z
  simp only [e,precisionPrice,Matrix.smul_apply,smul_eq_mul,gramWeight,
    show z = y ↔ y = z from eq_comm, mul_comm (rowWeight _ _ _ _ _ z)]
  exact u

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.precisionPrice
#print axioms XuGap.ColumnWeights.precision_bound
#print axioms XuGap.ColumnWeights.Weighted.both
