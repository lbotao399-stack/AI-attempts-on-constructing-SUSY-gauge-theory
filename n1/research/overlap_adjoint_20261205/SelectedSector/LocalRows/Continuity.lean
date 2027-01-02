import LocalRows.Interior
import LocalRows.Tangent

/-! The template arguments in a fixed gauge vary continuously with the entire fine configuration. A single neighborhood controls all marked directions. -/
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

omit [NeZero n] in
theorem word_cont (p : List (Link n × Bool)) :
    Continuous (fun U : Config n => word U p) := by
  induction p with
  | nil => exact continuous_const
  | cons e p h =>
    have c := HeldChart.continuous_input.comp (continuous_apply (A := fun _ : Link n => SU2) e.1)
    simp only [word,value]
    split
    · exact c.mul h
    exact (adj.continuous.comp c).mul h

omit [Fintype S] in
theorem patch_cont (u : Fan n S J) : Continuous (fun U : Config n => u.inputs U) := by
  refine continuous_pi fun i => continuous_pi fun j => Continuous.sub ?_ continuous_const
  exact continuous_finsetSum _ fun k _ => (word_cont (u.list i j k)).const_smul (u.w k)

omit [Fintype S] [Fintype T] in
theorem input_cont (a : Predictor n S T J K I) :
    Continuous (fun U : Config n => a.input (gauge g U)) := by
  have c : Continuous (fun U : Config n => gauge g U) := by
    refine continuous_pi fun e => ?_
    unfold PatchGap.gauge
    fun_prop
  have d : Continuous (fun U : Config n => a.input U) :=
    (patch_cont a.l).prodMk ((patch_cont a.r).prodMk (continuous_pi fun i =>
      (word_cont (a.run i)).sub continuous_const))
  exact d.comp c

theorem open_valid (h : ‖a.input (gauge g U)‖ ≤ disk a.b m w) :
    ∀ᶠ W in 𝓝 U, ∀ᶠ y in 𝓝 (a.input (gauge g W)), valid (m := m) w a y :=
  ((input_cont g a).tendsto U).eventually (exact_disk _ _ _ h).eventually_nhds

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.word_cont
#print axioms XuGap.LocalRows.patch_cont
#print axioms XuGap.LocalRows.input_cont
#print axioms XuGap.LocalRows.open_valid
