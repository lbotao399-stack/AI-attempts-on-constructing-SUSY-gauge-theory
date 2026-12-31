import LocalRows.Motion

/-! Project the literal fine read to the coarse torus. This uses the odd centered root and the same torus distance at a seam. -/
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

open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (distance_add distance_reverse distance_self)
open AxialCopies (cell)
open HeldChart (left)
variable {P : ℕ} {o : ActualNativeFaceSelectorBall851.Site m}
    {L : Link m → E →L[ℝ] (Fin 3 → ℝ)} {y z : Site m} {W : ℝ}

variable (q : Admitted a d V seeds h F C R B₀ s t δ r k) (bs : Bonds a F C R s)
    (sq : Squares a M) (margin : (↑(2*M+1):ℝ) ≤ 10*r)
    (lt : t ≤ 1) (hw : 0 ≤ W) (le : ∀ e, ‖L e‖ ≤ W*tau P o e.1)
    (Y : E → Terms H l m) (inside : Inside a (liveLinks l m (center l) seeds tree r) G F C w V)

include q bs in
theorem bond_range {e : Link (l*m)} (he : e ∈ (a.bond i b).links) :
    nativeSupDist (anchor b.1) (anchor (cell l m (center l) e.1)) ≤ B₀ := by
  have d := AxialCopies.all_reads (bs.lengths i b) he
  rw [bs.start] at d
  have k : nativeSupDist (anchor (AxialCopies.root l b.1)) (anchor e.1) ≤ B₀*l :=
    d.trans (by have v := q.size; have u := q.range; omega)
  rw [← AxialCopies.root_cell (l := l) q.odd b.1,AxialCopies.cell_at,AxialCopies.cell_at]
  exact OccupiedCover.parent_distance _ k

include q bs lt hw le in
theorem bond_motion (N : ℕ) (i : H) (b : Link m) :
    ∀ e ∈ (a.bond i b).links, Jet N (0:E) t (scale P (max 1 B₀) W o b.1) (linkCost N)
      (fun y => fundamental (copied l (center l) (left L V t y) e)) := by
  intro e he
  exact copied_jet N V q.pos.le lt (scale_nn hw) (nearby hw le
    ((bond_range q bs he).trans (le_max_right _ _)))

include q sq lt hw le in
theorem square_motion (N : ℕ) (i : H) (p : Plaquette (l*m)) :
    ∀ e ∈ a.read.square i p, Jet N (0:E) t (scale P (max 1 B₀) W o (cell l m (center l) p.1))
      (linkCost N) (fun y => fundamental (copied l (center l) (left L V t y) e)) := by
  intro e he
  exact copied_jet N V q.pos.le lt (scale_nn hw) (nearby hw le
    ((AxialCopies.square_range sq he).trans (le_max_left _ _)))

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.bond_range
#print axioms XuGap.LocalRows.bond_motion
#print axioms XuGap.LocalRows.square_motion
