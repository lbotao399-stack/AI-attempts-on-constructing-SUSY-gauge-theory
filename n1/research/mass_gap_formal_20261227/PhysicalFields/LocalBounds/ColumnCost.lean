import LocalBounds.OddBumps
import XuGap.BandColumns

/-!
# A single-sector estimate whose constant also works across sectors

The right input cut at energy one is the zeroth unit shell. The
summation over all output panels has no dependence on the sector.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4700

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e r : ℝ}
local notation "OpH" => H →L[ℂ] H
variable (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (A : Point s) (f : TimeTest)

def Compose.columnCost (n : ℕ) (C : ℝ) (f : TimeTest) : ℝ :=
  2 * |3^(n+2) * weightIntegral (volume : Measure ℝ) * (C * 2^n) *
    blockTest volume (1:ℝ) (n+2) f|

theorem Compose.line_panel (x : Spacetime) (j : ℕ) (v : H) :
    s.panel j (s.right zero_le_one (lineOperator g pos A f x) v) =
      Chart.average (Chart.line x) m A f j 0 v := by
  have p : s.panel 0 = s.P 1 := by simp [Sector.panel,Sector.lower]
  have hv : s.cut.core zero_le_one v ∈ s.shell 0 := by
    apply s.in_shell.mpr
    change s.panel 0 (s.P 1 v) = s.P 1 v
    rw [← p,← ContinuousLinearMap.mul_apply,s.panel_idem]
  refine (Chart.on_shell (Chart.line x) g pos A f j 0 hv).trans ?_
  change Chart.average (Chart.line x) m A f j 0 (s.P 1 v) = _
  rw [Chart.average,ContinuousLinearMap.integral_apply (Chart.integrable _ _ _ _ _ _),
    ContinuousLinearMap.integral_apply (Chart.integrable _ _ _ _ _ _)]
  apply integral_congr_ae
  filter_upwards with t
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,← p,
    ← ContinuousLinearMap.mul_apply,Chart.matrix,mul_assoc _ (s.panel 0),s.panel_idem]

theorem Compose.line_column_cost (x : Spacetime) :
    ‖s.right zero_le_one (lineOperator g pos A f x)‖ ≤ columnCost A.order A.cost f := by
  let K := 3^(A.order+2) * weightIntegral (volume : Measure ℝ) * Chart.cost A *
    blockTest volume (1:ℝ) (A.order+2) f
  let B := fun j => Chart.average (Chart.line x) m A f j 0
  have hb (j : ℕ) : ‖B j‖ ≤ |K| * (1+(j:ℝ)+(↑(0:ℕ):ℝ))^A.order /
      (1+|(j:ℝ)-(↑(0:ℕ):ℝ)|)^(A.order+2) := by
    refine (unit_smear volume f (A.order+2) A.order (s.unit_interval pos j)
      (s.unit_interval pos 0) (Chart.continuous (Chart.line x) m A j 0)
      (Chart.point (Chart.line x) m A j 0) (Chart.derivative (Chart.line x) m A g j 0)).trans ?_
    change _ * blockTest volume (1:ℝ) _ f ≤ _
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)) (by positivity))
    unfold K
    ring_nf
    exact le_rfl
  have hs (v : H) : Tendsto (fun n => ∑ j ∈ Finset.range n, B j v) atTop
      (𝓝 (s.right zero_le_one (lineOperator g pos A f x) v)) := by
    simpa only [line_panel g pos A f x, B] using
      s.panels_limit (s.right zero_le_one (lineOperator g pos A f x) v)
  simpa only [Nat.cast_zero,mul_zero,add_zero,one_pow,mul_one,K,Chart.cost,columnCost]
    using full_column_bound (abs_nonneg K) 0 A.order hb hs

#print axioms XuGap.Compose.line_panel
#print axioms XuGap.Compose.line_column_cost
end XuGap
