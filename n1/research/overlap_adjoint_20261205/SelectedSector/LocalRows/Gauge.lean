import LocalRows.Input

/-! Place the fixed endpoint matrices inside the compact input ball. Their values may vary with the chosen local patch. No derivative falls on the gauge. -/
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

open PatchGap (wrap gauge)
def rotate (v : (Mat2 × Mat2) × Mat2) := v.1.1 * v.2 * adj v.1.2

theorem smooth_rotate : ContDiff ℝ ∞ rotate :=
  (contDiff_fst.fst.mul contDiff_snd).mul (adj.contDiff.comp contDiff_fst.snd)

def rotateCost (N : ℕ) (A : ℝ) := lift N (max 2 A) smooth_rotate

include ht lt hd in
theorem Jet.wrap {f : E → Mat2} (p : Jet N x t D A f) (g k : SU2) :
    Jet N x t D (rotateCost N A) (fun y => PatchGap.wrap g k (f y)) :=
  (((frozen (N := N) (x := x) ht hd g).tuple ht hd (frozen ht hd k)).pair ht hd p).post
    ht lt hd smooth_rotate

variable (g : Site n → SU2)

include ht lt hd h in
theorem gauge_jet (e : Link n) :
    Jet N x t D (rotateCost N A) (fun y => fundamental (gauge g (V y) e)) :=
  (h e).wrap ht lt hd (g e.1) (g (advance e.1 e.2))

include ht lt hd h in
theorem turned (len : a.Length F C) (z : Coordinate n) :
    Jet N x t D (3*dataCost N (rotateCost N A) (max F C)) (fun y => a.turned (V y) z g) := by
  have p : ∑ i, |PatchGap.rot (g z.1.1) i z.2| ≤ 3 := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => PatchGap.rot_le (g z.1.1) i z.2)).trans ?_
    norm_num
  exact combine ht hd (fun i => PatchGap.rot (g z.1.1) i z.2) (by norm_num : (1:ℝ) ≤ 3) p
    (fun i y => a.diff (gauge g (V y)) (z.1,i)) (data_one _ _ _)
    (fun i => diff ht lt hd (gauge_jet ht lt hd h g) len _)

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.rotate
#print axioms XuGap.LocalRows.smooth_rotate
#print axioms XuGap.LocalRows.rotateCost
#print axioms XuGap.LocalRows.Jet.wrap
#print axioms XuGap.LocalRows.gauge_jet
#print axioms XuGap.LocalRows.turned
