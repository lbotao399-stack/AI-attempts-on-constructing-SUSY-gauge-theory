import LocalRows.Continuity
import LocalRows.Plaquette

/-! Each retained bond receives just one fixed axial gauge, shared across colors, derivative orders and every input coordinate. -/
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

def retained (a : Geometry H l m S T J K I) (live : Finset (Link (l*m))) (i : H) (b : Link m) :=
  ∃ e ∈ a.read.bond i b, e ∈ live

def Inside (a : Geometry H l m S T J K I) (live : Finset (Link (l*m)))
    (G : H → Link m → Site (l*m) → SU2) (F C : ℕ) (w : ℝ) (V : Config m) :=
  ∀ i b, retained a live i b →
    ‖(a.bond i b).input (gauge (G i b) (copied l (center l) V))‖ ≤
      disk (a.bond i b).b (max F C) w

include q bs in
theorem frames (tree : Finset (Link (l*m))) :
    ∃ G, Inside a (liveLinks l m (center l) seeds tree r) G F C (slopeCap B₀ F C k s) V := by
  classical
  let live := liveLinks l m (center l) seeds tree r
  let G (i : H) (b : Link m) : Site (l*m) → SU2 :=
    if u : retained a live i b then frame l (center l) V u.choose.1 B₀ else 1
  refine ⟨G, fun i b u => ?_⟩
  have p := AxialCopies.bond_weak (tree := tree) q bs u.choose_spec.1 u.choose_spec.2
  dsimp only [G]
  rw [dif_pos u]
  exact interior _ q.pos q.bound q.nn q.small (bs.templates i b) p

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.retained
#print axioms XuGap.LocalRows.Inside
#print axioms XuGap.LocalRows.frames
