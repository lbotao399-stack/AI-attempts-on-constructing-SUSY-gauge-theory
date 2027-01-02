import LocalRows.Color

/-! Exact values on the analytic branch, with the original minimizing predictor computed before either endpoint gauge is undone. -/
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

open PatchGap (vary vary_zero slope rightRead)
variable {U : Config n}

def valid (a : Predictor n S T J K I) (p : Input S T I) :=
  a.b.good p ∧ safe a.b m w p = PatchGap.normalize (a.b.mean p)

theorem chosen (ok : valid (m := m) w a (a.input (gauge g U))) :
    field (m := m) g w forward a U = fundamental (orient forward (predict a U)) := by
  have e : wrap (g a.start) (g a.finish) (fundamental (predict a U)) =
      PatchGap.normalize (a.b.mean (a.input (gauge g U))) :=
    ((a.realized _ ok.1).2 _).mp (a.chosen_gauge U g (AxialCopies.predicts _ _))
  rw [field,ok.2,← e,PatchGap.undo_wrap,face_fund]

theorem actual_noise (ok : valid (m := m) w a (a.input (gauge g U))) (v : SU2) (c : Fin 3) :
    noise (m := m) g w forward a U v c =
      coord c (fundamental (orient forward v * (orient forward (predict a U))⁻¹)) := by
  rw [noise,project,chosen g w forward ok,face_fund,fund_mul,fund_inv]
  rfl

theorem face_deriv {f : ℝ → Mat2} {u : Mat2} (p : HasDerivAt f u 0) :
    HasDerivAt (fun r => face forward (f r)) (face forward u) 0 := by
  cases forward
  · exact adj.hasFDerivAt.comp_hasDerivAt _ p
  exact p

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.valid
#print axioms XuGap.LocalRows.chosen
#print axioms XuGap.LocalRows.actual_noise
#print axioms XuGap.LocalRows.face_deriv
