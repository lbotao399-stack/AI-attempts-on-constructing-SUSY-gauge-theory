import LocalRows.Word
import LocalRows.Linear

/-! Average the ordered pairs in their original probabilities and subtract the flat word after averaging. The cost does not depend on the number of order labels. -/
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
theorem average (w : J → ℝ) (nn : ∀ j, 0 ≤ w j) (one : ∑ j, w j = 1)
    (v : J → E → Y) (a : 1 ≤ A) (p : ∀ i, Jet N x t D A (v i)) :
    Jet N x t D A (fun y => ∑ i, w i • v i y) := by
  have b : ∑ j, |w j| ≤ 1 := by simp only [abs_of_nonneg (nn _),one,le_refl]
  simpa only [one_mul] using combine ht hd w (le_refl 1) b v a p

theorem remove_one : ContDiff ℝ ∞ (fun y : Mat2 => y - 1) :=
  contDiff_id.sub contDiff_const

def dataCost (N : ℕ) (A : ℝ) (m : ℕ) :=
  max (budget N A m) (lift N (budget N A m) remove_one)

theorem data_one (N : ℕ) (A : ℝ) (m : ℕ) : 1 ≤ dataCost N A m :=
  (budget_one N A m).trans (le_max_left _ _)

include ht lt hd in
theorem Jet.remove {f : E → Mat2} (p : Jet N x t D (budget N A m) f) :
    Jet N x t D (dataCost N A m) (fun y => f y-1) :=
  (p.post ht lt hd remove_one).enlarge ht hd (le_max_right _ _)

omit [NeZero n] in
include ht lt hd h in
theorem words (le : p.length ≤ m) :
    Jet N x t D (budget N A m) (fun y => word (V y) p) := by
  cases p with
  | nil =>
    simp only [word]
    exact fixed ht hd (budget_one _ _ _) (by rw [norm_one]; exact budget_one _ _ _)
  | cons q p => exact (path ht lt hd h (q.1,0) le).fst

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.average
#print axioms XuGap.LocalRows.remove_one
#print axioms XuGap.LocalRows.dataCost
#print axioms XuGap.LocalRows.data_one
#print axioms XuGap.LocalRows.Jet.remove
#print axioms XuGap.LocalRows.words
