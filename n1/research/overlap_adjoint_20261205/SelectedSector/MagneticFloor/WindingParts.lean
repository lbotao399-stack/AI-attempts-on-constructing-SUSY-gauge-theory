import SelectedSector.WindingRows
import SelectedSector.WindingDifference

/-! The real scalar extraction is the first coordinate. Apply the
triangle inequality only between the two AP readings or the two P
readings for convergence. Domination uses the winding direction. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {X : ℕ → ℕ → Type} [∀ s N, NormedAddCommGroup (X s N)]
    [∀ s N, NormedSpace ℂ (X s N)]
    {A T P U : ∀ s N, ℂ × X s N}

omit [∀ s N, NormedSpace ℂ (X s N)] in
theorem winding_coord (s N : ℕ) (x y : ℂ × X s N) :
    |x.1.re - y.1.re| ≤ dist x y := by
  rw [Prod.dist_eq,dist_eq_norm,←Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (le_max_left _ _)

def rootScalar (P : ∀ s N, ℂ × X s N) (s N : ℕ) := (P s N).1.re

def windingRow (A P : ∀ s N, ℂ × X s N) (s N : ℕ) :=
  rootScalar P s N - rootScalar A s N

variable (h : WindingRows A T P U)

theorem WindingRows.original (N s : ℕ) (hs : s ≤ N) :
    |windingRow A P s N| ≤ h.W*Real.exp (-(h.c*h.b^s)) :=
  (winding_coord (X:=X) s N (P s N) (A s N)).trans
    ((le_add_of_nonneg_right dist_nonneg).trans (h.wind _ _ hs))

theorem WindingRows.auxiliary (N s : ℕ) (hs : s ≤ N) :
    |windingRow T U s N| ≤ h.W*Real.exp (-(h.c*h.b^s)) :=
  (winding_coord (X:=X) s N (U s N) (T s N)).trans
    ((le_add_of_nonneg_left dist_nonneg).trans (h.wind _ _ hs))

include h in
theorem WindingRows.scalar (s : ℕ) :
    Tendsto (fun N => windingRow A P s N - windingRow T U s N) atTop (𝓝 0) := by
  refine vanishing_bound (g := fun N => dist (P s N) (U s N) + dist (A s N) (T s N))
    (by simpa using (h.fixed s).add (h.ap s)) ?_
  refine Eventually.of_forall fun N => ?_
  rw [Real.norm_eq_abs,windingRow,windingRow,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (winding_coord (X:=X) s N (P s N) (U s N))
    (winding_coord (X:=X) s N (A s N) (T s N)))

#print axioms XuGap.SelectedSector.winding_coord
#print axioms XuGap.SelectedSector.rootScalar
#print axioms XuGap.SelectedSector.windingRow
#print axioms XuGap.SelectedSector.WindingRows.original
#print axioms XuGap.SelectedSector.WindingRows.auxiliary
#print axioms XuGap.SelectedSector.WindingRows.scalar
end XuGap.SelectedSector
