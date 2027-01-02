import SelectedSector.WindingParts

/-! At a fixed physical volume the sum is over all extracted
roots and all levels. Compare the two choices of scalar in P using
only the difference of their winding corrections. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {X : ℕ → ℕ → Type} [∀ s N, NormedAddCommGroup (X s N)]
    [∀ s N, NormedSpace ℂ (X s N)]
    {A T P U : ∀ s N, ℂ × X s N}
variable {V L : ℝ} (h : WindingRows A T P U)

def WindingRows.volumeCost (V L : ℝ) :=
  ∑' s : ℕ, (V * L^s)^4 * (h.W * Real.exp (-(h.c*h.b^s)))

theorem WindingRows.changes (hL : 1 ≤ L) (N : ℕ) :
    |windingSum V L (windingRow A P) N| ≤ h.volumeCost V L ∧
    |windingSum V L (windingRow T U) N| ≤ h.volumeCost V L :=
  ⟨winding_total h.base h.positive hL h.original N, winding_total h.base h.positive hL h.auxiliary N⟩

include h in
theorem WindingRows.relative (hL : 1 ≤ L) :
    Tendsto (fun N => windingSum V L (windingRow T U) N - windingSum V L (windingRow A P) N)
      atTop (𝓝 0) := by
  simpa only [neg_sub,neg_zero] using
    (winding_difference (V:=V) h.base h.positive hL h.original h.auxiliary h.scalar).neg

include h in
theorem WindingRows.relative_exp (hL : 1 ≤ L) :
    Tendsto (fun N => Real.exp (windingSum V L (windingRow T U) N -
      windingSum V L (windingRow A P) N) - 1) atTop (𝓝 0) := by
  simpa only [sub_zero,Real.exp_zero] using winding_exp
    (x:=fun N => windingSum V L (windingRow T U) N - windingSum V L (windingRow A P) N)
    (y:=fun _ => 0) (M:=0) (fun _ => le_rfl)
    (by simpa only [sub_zero] using h.relative (V:=V) hL)

#print axioms XuGap.SelectedSector.WindingRows.volumeCost
#print axioms XuGap.SelectedSector.WindingRows.changes
#print axioms XuGap.SelectedSector.WindingRows.relative
#print axioms XuGap.SelectedSector.WindingRows.relative_exp
end XuGap.SelectedSector
