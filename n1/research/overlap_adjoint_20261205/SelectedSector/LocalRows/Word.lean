import LocalRows.Letter

/-! At bounded length iterate the product rule on the value and tangent together. The ceiling is chosen before assigning the signed path or its marked coordinate. -/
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

def append (a : (Mat2 × Mat2) × (Mat2 × Mat2)) : Mat2 × Mat2 :=
  (a.1.1*a.2.1, a.1.2*a.2.1 + a.1.1*a.2.2)

theorem smooth_append : ContDiff ℝ ∞ append :=
  ((contDiff_fst.fst).mul contDiff_snd.fst).prodMk
    (((contDiff_fst.snd).mul contDiff_snd.fst).add
      (contDiff_fst.fst.mul contDiff_snd.snd))

def budget (N : ℕ) (A : ℝ) : ℕ → ℝ
  | 0 => 1
  | m+1 => max 1 (lift N (max (letterCost N A) (budget N A m)) smooth_append)

theorem budget_one (N : ℕ) (A : ℝ) (m : ℕ) : 1 ≤ budget N A m := by
  cases m
  · exact le_rfl
  exact le_max_left _ _

include ht lt hd in
theorem path (h : ∀ e, Jet N x t D A (fun y => fundamental (V y e)))
    (z : Coordinate n) {m : ℕ} (le : p.length ≤ m) :
    Jet N x t D (budget N A m) (fun y => (word (V y) p,linear (V y) z p)) := by
  induction p generalizing m with
  | nil =>
    simp only [word,linear]
    apply fixed ht hd (budget_one N A m)
    simpa only [Prod.norm_def,norm_one,norm_zero,max_eq_left zero_le_one] using
      budget_one N A m
  | cons e p ih =>
    cases m with
    | zero => simp at le
    | succ m =>
      have v := signed_jet (q := e) ht lt hd (h e.1) z
      have w := ih (Nat.le_of_succ_le_succ le)
      exact ((v.pair ht hd w).post ht lt hd smooth_append).enlarge ht hd (le_max_right _ _)

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.append
#print axioms XuGap.LocalRows.smooth_append
#print axioms XuGap.LocalRows.budget
#print axioms XuGap.LocalRows.budget_one
#print axioms XuGap.LocalRows.path
