import XuGap.PairedSource

/-!
# Paired signs on the original Haar law

At an inactive field the weighted integrand is exactly zero.
A zero vacuum Pfaffian on the active locus does not imply this.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

open MeasureTheory
open scoped ComplexOrder

variable {k : ℕ} {r : ActualU1FiniteRegulator} {c : ℂ}

theorem originalGauge_nonnegative (r : ActualU1FiniteRegulator) (U : r.gaugeConfig) :
    0 ≤ (ActualFiniteSU2OverlapU01.gaugeDensity r.beta U : ℂ) := by
  obtain ⟨V,rfl⟩ := (tupleConfig_bijective r.geometry.n).2 U
  rw [tupleConfig_density,Complex.zero_le_real]
  exact gaugeDensity_nonneg _ _

theorem completeMarks.original (U : r.gaugeConfig) {B : Matrix (Fin k) r.slots ℂ}
    (hb : completeMarks r.geometry.n B c) : 0 ≤ c * originalCorrected r U B := by
  rw [originalCorrected,originalJoint,mul_left_comm]
  by_cases h : originalActive r U
  · have hp := hb.nonnegative h 0 (pairShape_zero _) realCone_zero
    rw [pairedIntegral,pairPencil_zero] at hp
    exact mul_nonneg (originalGauge_nonnegative r U) hp
  unfold originalActive at h
  simp only [not_ne_iff.mp h,Complex.ofReal_zero,zero_mul,le_refl]

theorem originalPair_read {B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ}
    (hc : onOriginal r B)
    (hb : ∀ U, originalActive r U → completeMarks r.geometry.n (B U) c) :
    Integrable (fun U => c * originalCorrected r U (B U)) (linkMeasure r.geometry.n) ∧
    0 ≤ c * correctedRead r B := by
  refine ⟨(originalCorrected_integrable hc).const_mul _,?_⟩
  rw [correctedRead,actualU1_partition,← mul_div_assoc,← integral_const_mul,
    div_eq_mul_inv,← Complex.ofReal_inv]
  apply mul_nonneg _ (Complex.zero_le_real.mpr
    (inv_nonneg.mpr (majoranaPartition_pos r.geometry.even _).le))
  apply integral_nonneg
  intro U
  by_cases h : originalActive r U
  · exact (hb U h).original U
  unfold originalActive at h
  simp [originalCorrected,originalJoint,not_ne_iff.mp h]

end XuGap

#print axioms XuGap.originalGauge_nonnegative
#print axioms XuGap.completeMarks.original
#print axioms XuGap.originalPair_read
