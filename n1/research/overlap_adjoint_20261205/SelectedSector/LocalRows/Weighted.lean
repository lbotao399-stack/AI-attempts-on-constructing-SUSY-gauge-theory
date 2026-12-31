import LocalRows.Bounds

/-! The four actual local arrays satisfy their joint source and linear estimates under the polynomially weighted coarse directions. No maximum over the whole period enters the rate. -/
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

include q bs sq margin inside lt hw le in
theorem weighted (N : ℕ) :
    Bounds N a (liveLinks l m (center l) seeds tree r)
      (fun y => data a (liveLinks l m (center l) seeds tree r) G F C w (Y y) (left L V t y))
      P o t (rate N F C B₀ P w W s)
      (ceiling N F C (linkCost N) w s) (amplitude B₀ F C k s) := by
  have u : 0 ≤ rate N F C B₀ P w W s :=
    mul_nonneg (zero_le_one.trans ceiling_one) (mul_nonneg hw (by positivity))
  refine ⟨q.pos,lt,u,ceiling_one,amplitude_one,fun _ => supported _ _,?_,?_⟩
  · intro i p j α take p' target c
    rw [rate_apply]
    exact square_jets q Y lt (scale_nn hw) (link_large N) (HeldChart.left_center (t := t) L V)
      sq margin take target (square_motion q sq lt hw le N i p') c
  intro i b α take c
  have d : nativeSupDist (anchor b.1) (anchor b.1) ≤ max 1 B₀ := by rw [distance_self]; omega
  rw [rate_apply]
  exact bond_jets q bs Y lt (scale_nn hw) (link_large N) (HeldChart.left_center (t := t) L V)
    inside take (bond_motion q bs lt hw le N i b)
    (single N V q.pos.le lt (scale_nn hw) (nearby hw le d)) c

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.weighted
