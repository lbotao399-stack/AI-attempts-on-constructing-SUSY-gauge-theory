import LocalBounds.OperatorForm
import LocalBounds.Table

/-!
# Exact recovery of the original time-line smear

We first identify the form on any two energy shells, then let the
actual truncations of both vectors tend to the original vectors.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (A : Point s) (f : TimeTest) (n : ℕ)
local notation "OpH" => H →L[ℂ] H

theorem Compose.move_shell (m : Motion s) {j : ℕ} {u : D}
    (hu : u ∈ s.shell j) (x : Spacetime) : m.move x u ∈ s.shell j := by
  rw [s.in_shell]
  change s.panel j (m.U x u) = m.U x u
  rw [← ContinuousLinearMap.mul_apply,m.panel_action,ContinuousLinearMap.mul_apply,
    s.in_shell.mp hu]

theorem Compose.move_sum (m : Motion s) (x y : Spacetime) (u : D) :
    m.move x (m.move y u) = m.move (x+y) u := by
  apply Subtype.ext
  change (m.U x * m.U y) u = m.U (x+y) u
  rw [m.add]

theorem Compose.table_read (x : Spacetime) :
    weightedMap g pos f (A.order+3) (tableValue m A x) = lineOperator g pos A f x := by
  let B := weightedForm s (A.order+3) (tableValue m A x)
  have h {j k : ℕ} {u v : D} (hu : u ∈ s.shell j) (hv : v ∈ s.shell k) :
      ⟪u,(Chart.line 0).smear g pos B f v⟫_ℂ = ⟪u,(Chart.line x).smear g pos A f v⟫_ℂ := by
    rw [Chart.shell_form _ g pos B f hu hv,Chart.shell_form _ g pos A f hu hv]
    apply integral_congr_ae
    filter_upwards with r
    have step := table_shell A m x (move_shell m hu (r • basis 0)) (move_shell m hv (r • basis 0))
    rw [move_sum,move_sum] at step
    simp only [Chart.line,zero_add]
    exact congrArg (fun c : ℂ => f r * c) step
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  have p := (s.trunc_limit u).inner (𝕜:=ℂ) (Chart.limit (Chart.line 0) g pos B f v)
  have q := (s.trunc_limit u).inner (𝕜:=ℂ) (Chart.limit (Chart.line x) g pos A f v)
  refine tendsto_nhds_unique (p.congr' (Eventually.of_forall fun j => ?_)) q
  change ⟪s.trunc j u,(Chart.line 0).smear g pos B f (s.trunc j v)⟫_ℂ =
    ⟪s.trunc j u,(Chart.line x).smear g pos A f (s.trunc j v)⟫_ℂ
  simp only [Sector.trunc,map_sum,sum_inner,inner_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    h (s.part_mem b u) (s.part_mem a v)

#print axioms XuGap.Compose.move_shell
#print axioms XuGap.Compose.move_sum
#print axioms XuGap.Compose.table_read
end XuGap
