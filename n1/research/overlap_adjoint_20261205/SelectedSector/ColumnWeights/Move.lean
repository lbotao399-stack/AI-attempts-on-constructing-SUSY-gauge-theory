import ColumnWeights.Weighted

/-! Pay for moving the derivative rate between two positive sites by one exponential weight. All orders up to the chosen one use the same distance moment. -/
namespace XuGap.ColumnWeights
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open WindowJets (marked Prices RowsAt)
open WickJets (priced)
open LocalRows (tau tau_nn)
open SourceWeights (Estimates charge pullPrice pullRate transportRate faceSite bondSite)
open AxialCopies (Geometry Squares cell center root)
open PatchGap (Label Plaquette potential Data rows)
open PhysicalWindows (Coordinate parents keep held)
open Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N P B₀ M l m : ℕ} [NeZero l] [NeZero m]
    {t D A B W ρ Z k α β γ : ℝ} {f g : E → ℝ}

open Sprint19 (Rows Windows)
open PhysicalWindows (distance activeSet)
open SourceWeights (shiftCost moment)
variable {F : Type} [Fintype F] {o : ActualNativeFaceSelectorBall851.Site m} {x : E}
    {V : E → Rows (Coordinate (l*m)) F} {a : F → Coordinate (l*m)}
    {J : F → Coordinate (l*m) → ℝ} {T R C : ℝ}

variable (hρ : 0 < ρ) (hd : 0 ≤ D) (ht : 0 ≤ t)
    {y z : Coordinate (l*m)}

include hρ in
theorem relocation (N P : ℕ) (y z : Coordinate (l*m)) :
    shiftCost N P (project y) (project z) ≤
      moment ρ (P*N)*Real.exp (ρ*distance l m (center l) y z) := by
  rw [metric]
  exact SourceWeights.absorb hρ (SourceWeights.dist_nn _ _) _

include hρ hd in
theorem move_source (p : priced N x (D*tau P o (project z)) A f)
    (y : Coordinate (l*m)) :
    priced N x (D*tau P o (project y))
      (moment ρ (P*N)*Real.exp (ρ*distance l m (center l) y z)*A) f := by
  have q := SourceWeights.relocate_source hd p (project y)
  exact KernelJets.relax q (mul_nonneg hd tau_nn) le_rfl
    ((norm_nonneg _).trans (WindowJets.cost q)) (mul_le_mul_of_nonneg_right
      (relocation hρ N P y z) ((norm_nonneg _).trans (WindowJets.cost p)))

include hρ hd ht in
theorem move_linear (p : marked N x t (D*tau P o (project z)) A f)
    (y : Coordinate (l*m)) :
    marked N x t (D*tau P o (project y))
      (moment ρ (P*N)*Real.exp (ρ*distance l m (center l) y z)*A) f :=
  (SourceWeights.relocate ht hd p (project y)).expand ht (mul_nonneg hd tau_nn) le_rfl
    (mul_le_mul_of_nonneg_right (relocation hρ N P y z) p.nn)

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.relocation
#print axioms XuGap.ColumnWeights.move_source
#print axioms XuGap.ColumnWeights.move_linear
