import LocalRows.Small

/-! Through the prescribed order, every retained fine parent and every transport target have one small affine contribution and one marked linear response. -/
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

variable (q : Admitted a d V seeds h F C R B₀ s t δ r k) (bs : Bonds a F C R s)

variable [Fintype H] {U : E → Config m} (Y : E → Terms H l m)
    (lt : t ≤ 1) (hd : 0 ≤ D) (large : 2 ≤ A) (same : U x = V)
    (inside : Inside a (liveLinks l m (center l) seeds tree r) G F C w V)

variable (sq : Squares a M) (margin : (↑(2*M+1):ℝ) ≤ 10*r)
    (take : (i,Sum.inl (p,j,α)) ∈ parents (liveLinks l m (center l) seeds tree r) (potential a.read))
    (target : p' = p ∨ p' ∈ a.target i p)
    (localRate : ∀ e ∈ a.read.square i p', Jet N x t D A
      (fun y => fundamental (copied l (center l) (U y) e)))

include q sq margin take target localRate lt hd large same in
theorem square_jets (c : Fin 3) :
    let X := fun y => data a live G F C w (Y y) (U y)
    let v := ceiling N F C A w s
    WickJets.priced N x (v*D) (t*amplitude B₀ F C k s) (fun y => (X y).k i p' c) ∧
    ∀ z, WindowJets.marked N x t (v*D) v (fun y => (X y).d i p' c z) := by
  have v := local_word (V := fun y => copied l (center l) (U y)) q.pos.le lt hd
    (sq.loops i p').length large localRate c
  refine ⟨(v.enlarge q.pos.le hd square_le).small q.pos.le hd amplitude_one ?_, fun z => ?_⟩
  · rw [same]
    exact central_square (live := live) (G := G) (w := w) q sq margin take target c (Y x)
  have d := local_linear (V := fun y => copied l (center l) (U y)) q.pos.le lt hd
    (sq.loops i p').length large localRate c z
  exact marked q.pos.le lt hd (d.enlarge q.pos.le hd square_le)

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.square_jets
