import LocalRows.Squares

/-! The oriented copied noise uses the actual crossing sample and the same fixed axial frame in all entries. It has the same two bounds as a retained plaquette. -/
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

variable (take : (i,Sum.inr (b,α)) ∈ parents (liveLinks l m (center l) seeds tree r) (potential a.read))
    (localRate : ∀ e ∈ (a.bond i b).links, Jet N x t D A
      (fun y => fundamental (copied l (center l) (U y) e)))
    (own : Jet N x t D A (fun y => fundamental (U y b)))

include q bs take localRate own lt hd large same inside in
theorem bond_jets (c : Fin 3) :
    let X := fun y => data a (liveLinks l m (center l) seeds tree r) G F C w (Y y) (U y)
    let v := ceiling N F C A w s
    WickJets.priced N x (v*D) (t*amplitude B₀ F C k s) (fun y => (X y).bond i b c) ∧
    ∀ z, WindowJets.marked N x t (v*D) v (fun y => (X y).Q i b c z) := by
  have r0 := used take
  have u := bond_le (N := N) (F := F) (C := C) (A := A) (w := w) (bs.templates i b)
  have v := local_noise (V := fun y => copied l (center l) (U y)) q.pos.le lt hd (G i b)
    w (a.forward i b) (bs.lengths i b) large localRate own c
  have base := central_bond q bs inside take c (Y x)
  simp only [data,if_pos r0] at base ⊢
  refine ⟨(v.enlarge q.pos.le hd ((le_max_left _ _).trans u)).small q.pos.le hd amplitude_one ?_,
    fun z => ?_⟩
  · rw [same]
    exact base
  have j := local_reading (V := fun y => copied l (center l) (U y)) q.pos.le lt hd (G i b)
    w (a.forward i b) (bs.lengths i b) large localRate c z
  exact marked q.pos.le lt hd (j.enlarge q.pos.le hd ((le_max_right _ _).trans u))

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.bond_jets
