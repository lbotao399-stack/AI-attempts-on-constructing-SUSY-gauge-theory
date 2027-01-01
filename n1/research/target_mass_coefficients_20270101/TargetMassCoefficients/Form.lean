import TargetMassCoefficients.Word

/-! No sum over possible external positions is charged in the Hilbert norm bound. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped Real ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}
open DoubledMassNativeIntegrability
variable {c : SU2 → ℝ}

theorem dual (L X : FieldOp N) :
    ‖∑ i, ∑ j, L i j * X i j‖ ≤
      √(∑ i, ∑ j, ‖L i j‖ ^ 2) * √(∑ i, ∑ j, ‖X i j‖ ^ 2) := by
  have g := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun z : Component N × Component N => ‖L z.1 z.2‖)
    (fun z => ‖X z.1 z.2‖)
  simp only [Fintype.sum_prod_type (α₁ := Component N) (α₂ := Component N)] at g
  refine le_trans (b := ∑ i, ∑ j, ‖L i j‖ * ‖X i j‖) ?_ ?_
  · exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ => le_of_eq (norm_mul _ _)
  rw [← Real.sqrt_mul (by positivity)]
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr g

theorem variable_mark (β : ℝ) (hc : IsCutoff c)
    (L : GaugeField (N * 2) → FieldOp N)
    (hL : ∀ i j, AEStronglyMeasurable (fun U => L U i j) (gaugeMeasure (N * 2))) :
    AEStronglyMeasurable (fun U => nativeDensity β c (mark (L U)) U / vacuumZ N β c)
      (gaugeMeasure (N * 2)) := by
  simp_rw [mark_sum, div_eq_mul_inv]
  refine AEStronglyMeasurable.mul ?_ aestronglyMeasurable_const
  refine Finset.aestronglyMeasurable_fun_sum _ ?_
  intro i _
  refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hL i j).mul ?_
  exact (nativeDensity_integrable N β c hc (wick i j)).aestronglyMeasurable

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.dual
#print axioms TargetMassCoefficients.variable_mark
