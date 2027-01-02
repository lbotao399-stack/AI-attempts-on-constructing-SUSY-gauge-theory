import LocalRows.Frames

/-! Extend the retained bond values and the whole corresponding linear array without imposing any off-chart regularity on the original minimizing selection. All other entries are untouched. -/
namespace XuGap.LocalRows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open HeldChart (speed)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} {x : E} {t D A B : ℝ} {f : E → Y} {g : E → Z}

open AxialCopies (Geometry Terms Admitted Bonds Squares center frame copied entries slopeCap
  predict orient output)
open PhysicalWindows (Coordinate liveLinks parents keep held)
open PatchGap (Bond Data Plaquette potential coord gauge rows)
open ActualNativeFaceSelectorBall851 hiding Site
variable {l m : ℕ} [NeZero l] [NeZero m] {H S T J K I : Type}
    [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
    {a : Geometry H l m S T J K I} {d : Terms H l m} {V : Config m}
    {G : H → Link m → Site (l*m) → SU2}
    {tree live : Finset (Link (l*m))} {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {F C R B₀ M : ℕ} {s : Finset (Bond S T I)} {k δ r w : ℝ} {h i : H}
    {b : Link m} {p p' : Plaquette (l*m)} {α : Fin 3} {j : Fin 2}

def data (a : Geometry H l m S T J K I) (live : Finset (Link (l*m)))
    (G : H → Link m → Site (l*m) → SU2) (F C : ℕ) (w : ℝ)
    (d : Terms H l m) (V : Config m) : Data H (l*m) m := by
  classical
  exact { entries a d V with
    bond i b := if retained a live i b then
      noise (m := max F C) (G i b) w (a.forward i b) (a.bond i b) (copied l (center l) V) (V b)
      else (entries a d V).bond i b
    Q i b := if retained a live i b then
      reading (m := max F C) (G i b) w (a.forward i b) (a.bond i b) (copied l (center l) V)
      else (entries a d V).Q i b }

theorem supported (d : Terms H l m) (V : Config m) :
    PatchGap.Supported a.read (data a live G F C w d V) := by
  refine ⟨(AxialCopies.supported a d V).fine,(AxialCopies.supported a d V).target,?_⟩
  intro i b c z hz
  by_cases u : retained a live i b
  · simp only [data,if_pos u]
    exact no_read _ _ _ (fun k => hz (Finset.mem_union_left _ k)) _
  simp only [data,if_neg u]
  exact (AxialCopies.supported a d V).noise i b c z hz

theorem used [Fintype H] (u : (i, Sum.inr (b,α)) ∈ parents live (potential a.read)) :
    retained a live i b := (PhysicalWindows.selected (read := potential a.read)).mp u

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.data
#print axioms XuGap.LocalRows.supported
#print axioms XuGap.LocalRows.used
