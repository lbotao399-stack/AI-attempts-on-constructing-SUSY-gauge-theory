import LocalRows.Actual

/-! On the protected open set the normalized extension differentiates the genuine marked-link curve. This identifies the complete row for both bond orientations. -/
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

variable (ok : ∀ᶠ y in 𝓝 (a.input (gauge g U)), valid (m := m) w a y)

include ok in
theorem actual_tangent (z : Coordinate n) :
    HasDerivAt (fun r => fundamental (orient forward (predict a (vary U z r))))
      (impulseAt (m := m) g w forward a U z) 0 := by
  have e := a.turned_line U z g
  have c := e.continuousAt
  rw [ContinuousAt,vary_zero] at c
  have f := smooth_safe a.b m w
  have d := ((f.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ e)
  simp only [vary_zero] at d
  have v := face_deriv forward (PatchGap.wrap_deriv (g a.start)⁻¹ (g a.finish)⁻¹ d)
  apply v.congr_of_eventuallyEq
  filter_upwards [c.eventually ok] with r hr
  exact (chosen g w forward hr).symm

include ok in
theorem actual_row (c : Fin 3) (z : Coordinate n) :
    reading (m := m) g w forward a U c z =
      rightRead (fun V => orient forward (predict a V)) U c z := by
  rw [reading,project,chosen g w forward ok.self_of_nhds,rightRead,PatchGap.slope,
    ← (actual_tangent g w forward ok z).deriv]
  rfl

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.actual_tangent
#print axioms XuGap.LocalRows.actual_row
