import HeldChart.Change

/-! Inversion preserves the original probability Haar measure. Two uses of left invariance suffice. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set
open scoped ENNReal

theorem invert (f : SU2 → ℝ≥0∞) (h : Measurable f) :
    (∫⁻ U, f U⁻¹ ∂gaugeHaar) = ∫⁻ U, f U ∂gaugeHaar := by
  let g (U V : SU2) := f (U⁻¹ * V)
  have m : Measurable (Function.uncurry g) :=
    h.comp (measurable_fst.inv.mul measurable_snd)
  have e := lintegral_lintegral_swap (μ := gaugeHaar) (ν := gaugeHaar) m.aemeasurable
  have a (U : SU2) : (∫⁻ V, g U V ∂gaugeHaar) = ∫⁻ V, f V ∂gaugeHaar :=
    lintegral_mul_left_eq_self f U⁻¹
  have b (V : SU2) : (∫⁻ U, g U V ∂gaugeHaar) = ∫⁻ U, f U⁻¹ ∂gaugeHaar := by
    rw [← lintegral_mul_left_eq_self (fun U => g U V) V]
    simp only [g,_root_.mul_inv_rev, _root_.mul_assoc,inv_mul_cancel,mul_one]
  simp only [a,b,lintegral_const,measure_univ,mul_one] at e
  exact e.symm

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.invert
