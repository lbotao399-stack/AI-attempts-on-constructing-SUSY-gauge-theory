import TargetMassCoefficients.Form

/-! One global bound for every measurable external coefficient array on the same gauge field. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped Real ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}
open DoubledMassNativeIntegrability
variable {c : SU2 → ℝ}

def fieldCost (L : FieldOp N) : ℝ := ∑ i, ∑ j, ‖L i j‖ ^ 2

def joint (β : ℝ) (c : SU2 → ℝ) (L : GaugeField (N * 2) → FieldOp N)
    (U : GaugeField (N * 2)) : ℂ :=
  nativeDensity β c (mark (L U)) U / vacuumZ N β c

theorem insertion (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c)
    (L : GaugeField (N * 2) → FieldOp N)
    (hL : ∀ i j, AEStronglyMeasurable (fun U => L U i j) (gaugeMeasure (N * 2)))
    (hI : Integrable (fun U => fieldCost (L U) * ‖price β c 0 U‖) (gaugeMeasure (N * 2))) :
    Integrable (joint β c L) (gaugeMeasure (N * 2)) ∧
    (∫ U, ‖joint β c L U‖ ∂gaugeMeasure (N * 2)) ≤
      2 * √((∫ U, fieldCost (L U) * ‖price β c 0 U‖ ∂gaugeMeasure (N * 2)) *
        ‖actualCenterSecond N β c‖) := by
  have nn (U) : 0 ≤ fieldCost (L U) := by unfold fieldCost; positivity
  have iw : Integrable (fun U => √(fieldCost (L U)) ^ 2 * ‖price β c 0 U‖)
      (gaugeMeasure (N * 2)) := by simpa only [Real.sq_sqrt (nn _)] using hI
  have k := center_weight β hc s le_rfl _ iw
  simp only [Real.sq_sqrt (nn _), abs_of_nonneg (Real.sqrt_nonneg _), budget_eq β hc 2 le_rfl, center_second_coeff] at k
  have he : ∀ᵐ U ∂gaugeMeasure (N * 2),
      ‖joint β c L U‖ ≤ √(fieldCost (L U)) * centerSize β c U := by
    filter_upwards [] with U
    rw [joint, mark_value]
    exact dual _ _
  have hj := k.1.mono' (variable_mark β hc L hL) he
  exact ⟨hj, (integral_mono_ae hj.norm k.1 he).trans k.2⟩

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.fieldCost
#print axioms TargetMassCoefficients.joint
#print axioms TargetMassCoefficients.insertion
