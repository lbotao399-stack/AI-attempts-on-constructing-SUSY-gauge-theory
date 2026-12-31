import LocalRows.LocalJet

/-! The actual curvature and every entry of its one-link variation on a signed four-step traversal. Only the directions occurring in that traversal enter. -/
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

open PatchGap (possible coord)

def squareCost (N : ℕ) (A : ℝ) := lift N (budget N A 4) smooth_colors

variable (four : p.length = 4) (large : 2 ≤ A)
    (localRate : ∀ e ∈ possible p, Jet N x t D A (fun y => fundamental (V y e)))

include ht lt hd four large localRate in
theorem local_word (c : Fin 3) :
    Jet N x t D (squareCost N A) (fun y => coord c (word (V y) p)) := by
  have l := words (V := restrict (possible p) ∘ V) ht lt hd
    (restrict_jet ht hd large localRate) four.le
  unfold squareCost
  convert l.color ht lt hd c using 1
  funext y
  rw [same_value (restricted (possible p) (V y)) (Finset.Subset.refl _)]
  rfl

include ht lt hd four large localRate in
theorem local_linear (c : Fin 3) (z : Coordinate n) :
    Jet N x t D (squareCost N A) (fun y => coord c (linear (V y) z p)) := by
  have l := path (V := restrict (possible p) ∘ V) ht lt hd
    (restrict_jet ht hd large localRate) z four.le
  unfold squareCost
  convert l.snd.color ht lt hd c using 1
  funext y
  rw [(same_word (restricted (possible p) (V y)) (Finset.Subset.refl _) z).2]
  rfl

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.squareCost
#print axioms XuGap.LocalRows.local_word
#print axioms XuGap.LocalRows.local_linear
