import LocalRows.Germ

/-! Use a single derivative constant for the four-step words and the finite set of connector templates. All signed placements and all finite tori have disappeared before taking this bound. -/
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

open PatchGap (price projectionCost projection_nn)
open AxialCopies (meanCeiling conversion)

def bondCost (N F C : ℕ) (A w : ℝ) (p : Bond S T I) :=
  let v := readCost p N (max F C) A w
  max (projectCost N (faceCost N A) v) (projectCost N v v)

def ceiling (N F C : ℕ) (A w : ℝ) (s : Finset (Bond S T I)) :=
  1 + |squareCost N A| + ∑ p ∈ s, |bondCost N F C A w p|

theorem ceiling_one : 1 ≤ ceiling N F C A w s := by
  unfold ceiling
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => abs_nonneg _))

theorem square_le : squareCost N A ≤ ceiling N F C A w s :=
  ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))

theorem bond_le {p : Bond S T I} (u : p ∈ s) :
    bondCost N F C A w p ≤ ceiling N F C A w s :=
  ((le_abs_self _).trans (Finset.single_le_sum (s := s) (f := fun p => |bondCost N F C A w p|)
    (fun _ _ => abs_nonneg _) u)).trans (le_add_of_nonneg_left (by positivity))

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.bondCost
#print axioms XuGap.LocalRows.ceiling
#print axioms XuGap.LocalRows.ceiling_one
#print axioms XuGap.LocalRows.square_le
#print axioms XuGap.LocalRows.bond_le
