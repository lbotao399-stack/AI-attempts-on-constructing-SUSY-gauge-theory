import SelectedSector.BraReading
import SelectedSector.WindingTotals

/-! Vacuum energy (7a). Return to the same subtraction
on A and P, and independently on the two auxiliary integrals. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {X : ℕ → ℕ → Type} [∀ s N, NormedAddCommGroup (X s N)]
    [∀ s N, NormedSpace ℂ (X s N)]
    {A T P U : ∀ s N, ℂ × X s N}

variable (h : WindingRows A T P U) (V L : ℝ) {f g : ℕ → ℂ}

def windingReading (V L : ℝ) (A P : ∀ s N, ℂ × X s N) (f : ℕ → ℂ) (N : ℕ) :=
  (Real.exp (-windingSum V L (windingRow A P) N):ℂ) * f N

include h in
theorem WindingRows.recover (hL : 1 ≤ L) {M : ℝ} (hf : ∀ᶠ N in atTop, ‖f N‖ ≤ M)
    (t : braPair (P 0) (U 0) (windingReading V L A P f) (windingReading V L T U g)) :
    Tendsto (fun N => f N - g N) atTop (𝓝 0) := by
  exact compensated_density (x:=windingSum V L (windingRow A P))
    (y:=windingSum V L (windingRow T U)) hf
    (fun N => (le_abs_self _).trans (h.changes (V:=V) hL N).2)
    (h.relative_exp hL) (t.difference (h.fixed 0))

#print axioms XuGap.SelectedSector.windingReading
#print axioms XuGap.SelectedSector.WindingRows.recover
end XuGap.SelectedSector
