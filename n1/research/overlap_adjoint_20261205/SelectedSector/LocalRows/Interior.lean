import LocalRows.Color

/-! The same axial delay used in the Gram comparison already puts every weak patch input in the closed protected disk. -/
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

open PatchGap (wrap gauge coord)
open AxialCopies (predict orient)
variable (g : Site n → SU2) (w : ℝ) (forward : Bool)

open PatchGap (Bond price)
open AxialCopies (threshold slopeCap slopeCap_nn)
variable {U : Config n} {s : Finset (Bond S T I)} {δ k : ℝ} {R l B₀ : ℕ}

theorem interior (ht : 0 < t) (bd : δ ≤ k*t) (nn : 0 ≤ δ)
    (test : t ≤ threshold l R B₀ F C k s)
    (mem : a.b ∈ s) (weak : a.WeakPatch U g F C (16*B₀*δ)) :
    ‖a.input (gauge g U)‖ ≤ disk a.b (max F C) (slopeCap B₀ F C k s) := by
  have pos := slopeCap_nn (B := B₀) (F := F) (C := C) (s := s)
    (nonneg_of_mul_nonneg_left (nn.trans bd) ht)
  have z := (a.size _ ((a.start,0),0) weak.length weak.test weak.nn weak.small).base
  have c := AxialCopies.reaches (B := B₀) bd
    (AxialCopies.ceiling_price (F := F) (C := C) mem) nn
  have u := mul_le_mul_of_nonneg_left (test.trans (min_le_left _ _)) pos
  rw [← mul_div_assoc,mul_one] at u
  refine z.trans ?_
  rw [disk,abs_of_nonneg pos,← div_le_iff₀ (a.b.estimate _).pos,← div_mul_eq_mul_div]
  exact c.trans u

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.interior
