import ColumnWeights.Response

/-! Apply the same signed subtraction to a transported component or its local direct term. The offset carries a coupling factor already at order zero. -/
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

variable {H S T J K I : Type} [Fintype H] [Fintype S] [Fintype T]
    [Fintype J] [Fintype K] [Fintype I]
    {a : Geometry H l m S T J K I} {live fixed : Finset (Link (l*m))}
    {o : ActualNativeFaceSelectorBall851.Site m} {X : E → Data H (l*m) m}
    {i : H} {p : Plaquette (l*m)} {e : Link m} {c : Fin 3} {j : Fin 2}
    (b : Estimates N a live X P B₀ o t W D A B ρ Z k)

variable {y z : Site m} {u v : ℝ} (hu : ‖u‖ ≤ Z) (hv : ‖v‖ ≤ Z)

include b hu in
theorem difference
    (p : priced N (0:E) (α*tau P o y) (t*(β*B)) f)
    (q : priced N (0:E) (pullRate N P W*tau P o y) (t*pullPrice N P ρ Z k) g)
    (lo : 0 ≤ α) (hi : α ≤ rate N P W D) (le : β ≤ factor N P ρ Z) :
    priced N (0:E) (rate N P W D*tau P o y) (t*affine N P B ρ Z k) (fun w => u*(f w-g w)) :=
  WindowJets.scalar u hu (subtract
    (widen b.pos.le p (mul_nonneg lo tau_nn) (mul_le_mul_of_nonneg_right hi tau_nn)
      (mul_le_mul_of_nonneg_right le (zero_le_one.trans b.affine)))
    (widen b.pos.le q (mul_nonneg (SourceWeights.pullRate_nn b.velocity _ _) tau_nn)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) tau_nn) le_rfl))

include b hu hv in
theorem direct_offset
    (p : priced N (0:E) (D*2^P*tau P o y) (t*B) f)
    (q : priced N (0:E) (pullRate N P W*tau P o y) (t*pullPrice N P ρ Z k) g) :
    priced N (0:E) (rate N P W D*tau P o y) (t*affine N P B ρ Z k) (fun w => u*(v*f w-g w)) :=
  difference b hu (WindowJets.scalar v hv p) q
    (mul_nonneg b.rate (by positivity)) (direct_le b) (le_max_left _ _)

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.difference
#print axioms XuGap.ColumnWeights.direct_offset
