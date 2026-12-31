import LocalRows.Fan

/-! The two patch means and the entire connector array use one common bound. The estimate depends on the path ceilings before placement. -/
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

variable (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)

open PatchGap (value tangent word linear impulse adj)
open PhysicalWindows (Coordinate)
variable {n : ℕ} {V : E → Config n}
    {p : List (Link n × Bool)} {q : Link n × Bool} {z : Coordinate n}

open PatchGap (Fan Predictor Input Pairs)
variable [NeZero n] {S T J K I : Type} [Fintype S] [Fintype T]
    [Fintype J] [Fintype K] [Fintype I] {m F C : ℕ}
    {u : Fan n S J} {a : Predictor n S T J K I}
variable (h : ∀ e, Jet N x t D A (fun y => fundamental (V y e)))

include ht hd in
theorem Jet.tuple (u : Jet N x t D A f) (v : Jet N x t D A g) :
    Jet N x t D A (fun y => (f y,g y)) := by
  simpa only [max_self] using u.pair ht hd v

variable (len : a.Length F C)

include ht lt hd h len in
theorem input :
    Jet N x t D (dataCost N A (max F C)) (fun y => a.input (V y)) := by
  have l := fan (u := a.l) ht lt hd h (fun i j k => (len.left i j k).trans (le_max_left F C))
  have r := fan (u := a.r) ht lt hd h (fun i j k => (len.right i j k).trans (le_max_left F C))
  refine l.tuple ht hd (r.tuple ht hd (array ht hd (fun y i => word (V y) (a.run i)-1)
    (data_one _ _ _) (fun i => ?_)))
  exact (words (p := a.run i) ht lt hd h
    ((PatchGap.letters_length _ _).le.trans ((len.conn i).trans (le_max_right F C)))).remove ht lt hd

include ht lt hd h len in
theorem diff (z : Coordinate n) :
    Jet N x t D (dataCost N A (max F C)) (fun y => a.diff (V y) z) := by
  have l := varied (u := a.l) ht lt hd h (fun i j k => (len.left i j k).trans (le_max_left F C)) z
  have r := varied (u := a.r) ht lt hd h (fun i j k => (len.right i j k).trans (le_max_left F C)) z
  refine l.tuple ht hd (r.tuple ht hd (array ht hd (fun y i => linear (V y) z (a.run i))
    (data_one _ _ _) (fun i => ?_)))
  exact (path (p := a.run i) ht lt hd h z ((PatchGap.letters_length _ _).le.trans
    ((len.conn i).trans (le_max_right F C)))).snd.enlarge ht hd (le_max_left _ _)

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.Jet.tuple
#print axioms XuGap.LocalRows.input
#print axioms XuGap.LocalRows.diff
