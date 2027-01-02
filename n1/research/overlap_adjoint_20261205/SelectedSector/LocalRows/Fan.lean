import LocalRows.Average

/-! Normalized fixed orders for each of the two frame patches, with the very same stored coordinate marked in every signed path. -/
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

variable (len : ∀ i k j, (u.route i k j).length ≤ m)

include ht lt hd h len in
theorem fan :
    Jet N x t D (dataCost N A m) (fun y => u.inputs (V y)) := by
  refine array ht hd _ (data_one _ _ _) fun i =>
    array ht hd _ (data_one _ _ _) fun k => ?_
  have w (j : J) : (u.list i k j).length ≤ m :=
    (PatchGap.letters_length _ _).le.trans (len i k j)
  exact (average ht hd u.w u.nn u.total (fun j y => word (V y) (u.list i k j))
    (budget_one N A m) (fun j => words ht lt hd h (w j))).remove ht lt hd

include ht lt hd h len in
theorem varied (z : Coordinate n) :
    Jet N x t D (dataCost N A m) (fun y => u.variation (V y) z) := by
  refine array ht hd _ (data_one _ _ _) fun i =>
    array ht hd _ (data_one _ _ _) fun k => ?_
  have w (j : J) : (u.list i k j).length ≤ m :=
    (PatchGap.letters_length _ _).le.trans (len i k j)
  exact (average ht hd u.w u.nn u.total (fun j y => linear (V y) z (u.list i k j))
    (budget_one N A m) (fun j => (path ht lt hd h z (w j)).snd)).enlarge ht hd (le_max_left _ _)

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.fan
#print axioms XuGap.LocalRows.varied
