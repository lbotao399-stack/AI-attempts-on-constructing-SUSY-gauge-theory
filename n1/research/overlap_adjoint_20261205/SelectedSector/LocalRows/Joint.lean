import LocalRows.Weighted

/-! Choose the frames before the order, the source subtractions and the directions. On this choice the central array is the original one, and the same identity holds as a germ for arbitrary moving terms. -/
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

variable [Fintype H]

include inside in
theorem germ (L : Link m → E →L[ℝ] (Fin 3 → ℝ)) (t : ℝ) :
    (fun y => data a (liveLinks l m (center l) seeds tree r) G F C w (Y y) (left L V t y))
      =ᶠ[𝓝 0] (fun y => entries a (Y y) (left L V t y)) := by
  have c : Continuous (left L V t) := continuous_pi (HeldChart.left_cont L V)
  have e := c.tendsto 0
  rw [HeldChart.left_center] at e
  filter_upwards [e.eventually (agreement inside)] with y hy
  exact hy _

include q bs sq margin lt in
theorem joint (tree : Finset (Link (l*m))) :
    let live := liveLinks l m (center l) seeds tree r
    let v := slopeCap B₀ F C k s
    ∃ G, Inside a live G F C v V ∧
      ∀ (N P : ℕ) (o : ActualNativeFaceSelectorBall851.Site m) (W : ℝ) (L : Link m → E →L[ℝ] (Fin 3 → ℝ))
        (Y : E → Terms H l m), 0 ≤ W → (∀ e, ‖L e‖ ≤ W*tau P o e.1) →
        let X := fun y => data a live G F C v (Y y) (left L V t y)
        X 0 = entries a (Y 0) V ∧
        X =ᶠ[𝓝 0] (fun y => entries a (Y y) (left L V t y)) ∧
        Bounds N a live X P o t (rate N F C B₀ P v W s)
          (ceiling N F C (linkCost N) v s) (amplitude B₀ F C k s) := by
  obtain ⟨G,p⟩ := frames q bs tree
  refine ⟨G,p,fun N P o W L Y hw le => ?_⟩
  have e := germ Y p L t
  refine ⟨?_,e,weighted q bs sq margin lt hw le Y p N⟩
  simpa only [HeldChart.left_center] using e.self_of_nhds

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.germ
#print axioms XuGap.LocalRows.joint
