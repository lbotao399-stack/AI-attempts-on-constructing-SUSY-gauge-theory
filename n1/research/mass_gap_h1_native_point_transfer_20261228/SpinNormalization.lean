import D4Bridge.CurrentStress
import D4Bridge.PartnerFlux

/-! Use the same trace-restored physical stress for ordinary translations and for the left rotation. All three spin blocks have one common normalization. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D}
    {V τ : Type} [AddCommGroup V] [Module ℂ V] (F : PointMultiplet S V τ)
variable {κ : ℝ}
theorem unscaled_stress (hk : κ ≠ 0) (x y : SpinSlot) :
    (Complex.I*κ) • currentStress F κ x y = (1/2:ℂ) • (currentPair F x y + currentPair F y x) := by
  rw [currentStress,smul_smul]
  have a : (κ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  congr 1
  field_simp
  ring

theorem stress_mixed_read (hk : κ ≠ 0) (i k : Fin 2) :
    (Complex.I*κ) • currentStress F κ (i,0) (k,1) = F.fields.mixed i k := by
  rw [unscaled_stress F hk]
  rfl

theorem normalized_trace (hk : κ ≠ 0) :
    (Complex.I*κ) • traceCorrection (currentStress F κ) = -F.fields.metricTrace := by
  have sym (x y : SpinSlot) : currentStress F κ x y = currentStress F κ y x := by
    rw [currentStress,currentStress,add_comm (currentPair F x y)]
  rw [traceCorrection,sym (0,1) (1,0),sym (1,1) (0,0)]
  simp only [smul_neg,smul_add,smul_sub,stress_mixed_read F hk,RotationFields.metricTrace]
  module

theorem current_pp (hk : κ ≠ 0) (i k : Fin 2) :
    (Complex.I*κ) • fzStress F κ (i,0) (k,0) = F.fields.Tpp i k := by
  rw [fzStress,smul_add,unscaled_stress F hk]
  simp only [spinMetric,spinEps,if_true,mul_zero,zero_smul,smul_zero,add_zero]
  rfl

theorem current_mm (hk : κ ≠ 0) (i k : Fin 2) :
    (Complex.I*κ) • fzStress F κ (i,1) (k,1) = F.fields.Tmm i k := by
  rw [fzStress,smul_add,unscaled_stress F hk]
  simp only [spinMetric,spinEps,if_true,mul_zero,zero_smul,smul_zero,add_zero]
  rfl

theorem current_pm (hk : κ ≠ 0) (i k : Fin 2) :
    (Complex.I*κ) • fzStress F κ (i,0) (k,1) = F.fields.Tpm i k := by
  rw [fzStress,smul_add,stress_mixed_read F hk,smul_comm (Complex.I*κ),
    normalized_trace F hk,smul_neg,← sub_eq_add_neg]
  simp [RotationFields.Tpm,spinMetric,spinEps,spinEpsilon]

#print axioms XuGap.NativeSchwartz.unscaled_stress
#print axioms XuGap.NativeSchwartz.stress_mixed_read
#print axioms XuGap.NativeSchwartz.normalized_trace
#print axioms XuGap.NativeSchwartz.current_pp
#print axioms XuGap.NativeSchwartz.current_mm
#print axioms XuGap.NativeSchwartz.current_pm
end XuGap.NativeSchwartz
