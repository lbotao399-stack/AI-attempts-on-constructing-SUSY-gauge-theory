import LocalRows.Weight

/-! A one-link variation only pays its own operator norm, with the same multiplicative constant at all coarse sites. Internal copies are constant. -/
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

def linkCost (N : ℕ) := 2+(N.factorial:ℝ)*(HeldChart.all_controls N).choose

theorem link_large (N : ℕ) : 2 ≤ linkCost N :=
  le_add_of_nonneg_right (mul_nonneg (by positivity)
    (zero_le_one.trans (HeldChart.all_controls N).choose_spec.1.large))

omit [NeZero m] in
theorem single (N : ℕ) (V : Config m) (ht : 0 ≤ t) (lt : t ≤ 1)
    (hd : 0 ≤ D) (le : ‖L b‖ ≤ D) :
    Jet N (0:E) t D (linkCost N) (fun y => fundamental (left L V t y b)) := by
  have p := HeldChart.left_rate (fun _ : Unit => L b) (fun _ => V b) ht lt hd (fun _ => le)
    (HeldChart.all_controls N).choose_spec.1 (HeldChart.all_controls N).choose_spec.2
  exact ⟨(by linarith [link_large N]),(unit _).trans (link_large N),p.self_of_nhds ()⟩

theorem copied_jet (N : ℕ) (V : Config m) (ht : 0 ≤ t) (lt : t ≤ 1)
    (hd : 0 ≤ D) {e : Link (l*m)} (le : ‖L (AxialCopies.bond l m e)‖ ≤ D) :
    Jet N (0:E) t D (linkCost N)
      (fun y => fundamental (copied l (center l) (left L V t y) e)) := by
  unfold copied
  split
  · exact single N V ht lt hd le
  exact (frozen ht hd _).enlarge ht hd (link_large N)

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.linkCost
#print axioms XuGap.LocalRows.link_large
#print axioms XuGap.LocalRows.single
#print axioms XuGap.LocalRows.copied_jet
