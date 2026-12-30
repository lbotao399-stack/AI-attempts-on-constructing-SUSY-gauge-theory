import SeaWidths.Collection

/-! Every bound is only needed on active configurations. Constants may depend on the finite cutoff. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaWidths

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}

structure Controlled (s : ActualU1ResidualStage) (f : Family s) (A : ℝ) : Prop where
  meas : Measurable f
  bound : ∀ U, Active s.reference.beta U s.mass → ‖col (f U)‖ ≤ A

theorem col_add {n : ℕ} (f g : Row n) : col (f + g) = col f + col g := rfl

theorem col_scale {n : ℕ} (f : Row n) (z : ℂ) : col (z • f) = z • col f := rfl

theorem control_add (hf : Controlled s f A) (hw : Controlled s w B) :
    Controlled s (f+w) (A+B) := by
  refine ⟨hf.meas.add hw.meas, fun U hu => ?_⟩
  rw [Pi.add_apply,col_add]
  exact (norm_add_le _ _).trans (add_le_add (hf.bound U hu) (hw.bound U hu))

theorem control_scale (hf : Controlled s f A) (z : ℂ) :
    Controlled s (z • f) (‖z‖ * A) := by
  refine ⟨hf.meas.const_smul z, fun U hu => ?_⟩
  rw [Pi.smul_apply,col_scale,norm_smul]
  exact mul_le_mul_of_nonneg_left (hf.bound U hu) (norm_nonneg _)

theorem control_square (hf : Controlled s f A) (U : Field s)
    (hu : Active s.reference.beta U s.mass) : ‖col (f U)‖^2 ≤ A^2 :=
  pow_le_pow_left₀ (norm_nonneg _) (hf.bound U hu) _

theorem mass_ok (hf : Controlled s f A) :
    Measurable (fun U => sea s U * ‖col (f U)‖^2) :=
  (sea_continuous s).measurable.mul (((col_continuous (n:=s.reference.geometry.n)).norm.measurable.comp hf.meas).pow_const _)

#print axioms XuGap.SeaWidths.Controlled
#print axioms XuGap.SeaWidths.col_add
#print axioms XuGap.SeaWidths.col_scale
#print axioms XuGap.SeaWidths.control_add
#print axioms XuGap.SeaWidths.control_scale
#print axioms XuGap.SeaWidths.control_square
#print axioms XuGap.SeaWidths.mass_ok

end XuGap.SeaWidths
