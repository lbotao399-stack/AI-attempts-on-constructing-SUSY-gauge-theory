import XuGap.Sprint01FiniteIntegration
import XuGap.PartitionPositive

/-!
# The actual normalized physical expectation and its first derivative

The rows may contain any continuous, mass-independent gauge coefficients.
At a supported configuration the derivative ket is determined even when
its empty coefficient is zero. Only the integrated denominator is divided
out. Its positivity is the pinned U02 theorem.
-/
noncomputable section
namespace XuGap.Sprint01
open MeasureTheory Filter Topology Finset
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01

attribute [local instance] slot_nonzero
variable {n k : ℕ} [NeZero n]

theorem movingRowsSpan (f : Config n → Fin k → Test (Slot n)) :
    MassSpan (fun m (U : Config n) => fieldWord U m k (f U)) := by
  have hn := NeZero.ne (slotCount n)
  unfold fieldWord orderedWord
  simp only [dif_neg hn]
  split_ifs
  · simp only [div_eq_mul_inv, orderedMatrix, massAffine, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    apply MassSpan.mul _ (MassSpan.const _)
    apply MassSpan.sumFinite
    intro π
    apply MassSpan.mul (MassSpan.const _)
    apply MassSpan.prodFinite
    intro j
    apply MassSpan.add (MassSpan.const _)
    exact MassSpan.simple _ _
  · exact MassSpan.const _

variable (r : XuGap.ActualU1FiniteRegulator)

def weightedMark (f : r.gaugeConfig → Fin k → Test r.slots) (U : r.gaugeConfig) :=
  (gaugeDensity r.beta U:ℂ) * massGenerator r.geometry.n (original U) (blade (f U))

theorem sourceResponse (f : r.gaugeConfig → Fin k → Test r.slots) (hf : Continuous f) :
    Integrable (weightedMark r f) (linkMeasure r.geometry.n) ∧
    HasDerivAt (fun m => numerator r.beta m k f)
      (∫ U, weightedMark r f U ∂linkMeasure r.geometry.n) 0 := by
  have sp := (MassSpan.const (fun U : r.gaugeConfig => (gaugeDensity r.beta U:ℂ))).mul
    (movingRowsSpan f)
  apply sp.differentiate
  · intro m
    exact actual_weighted_word_integrable r.beta m k f hf (actual_slack_admitted r.beta)
  intro U
  have h := (ketDerivative U (blade (f U))).const_mul (gaugeDensity r.beta U:ℂ)
  simp_rw [field_read] at h
  by_cases hu : gaugeDensity r.beta U = 0
  · simpa only [weightedMark, hu, Complex.ofReal_zero, zero_mul] using h
  rw [ketIdentification r.geometry.even hu] at h
  exact h

theorem normalizerResponse (hν : ∀ U : r.gaugeConfig,
    gaugeDensity r.beta U ≠ 0 → (4:ℤ) ∣ indexValue r U) :
    HasDerivAt (fun m => denominator (n := r.geometry.n) r.beta m) 0 0 := by
  let f := fun (_ : r.gaugeConfig) (j : Fin 0) => (Fin.elim0 j : Test r.slots)
  have h := (sourceResponse r f continuous_const).2
  have hz (U : r.gaugeConfig) : weightedMark r f U = 0 := by
    by_cases hu : gaugeDensity r.beta U = 0
    · simp [weightedMark, hu]
    rw [weightedMark, blade_nil, ← reference_bra r.geometry.even, generatorVacuum r.geometry.even,
      vacuumMark r U hu (hν U hu), mul_zero]
  simp_rw [hz, integral_zero] at h
  simpa only [f, numerator_empty] using h

theorem physicalResponse (hν : ∀ U : r.gaugeConfig,
    gaugeDensity r.beta U ≠ 0 → (4:ℤ) ∣ indexValue r U)
    (f : r.gaugeConfig → Fin k → Test r.slots) (hf : Continuous f) :
    HasDerivAt (fun m => expectation r.beta m k f)
      ((∫ U, weightedMark r f U ∂linkMeasure r.geometry.n) /
        denominator (n := r.geometry.n) r.beta 0) 0 := by
  have hn : denominator (n := r.geometry.n) r.beta 0 ≠ 0 := actual_partition_ne_zero r
  have hd := (sourceResponse r f hf).2.div (normalizerResponse r hν) hn
  unfold expectation
  convert hd using 1
  field_simp
  ring

end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.movingRowsSpan
#print axioms XuGap.Sprint01.weightedMark
#print axioms XuGap.Sprint01.sourceResponse
#print axioms XuGap.Sprint01.normalizerResponse
#print axioms XuGap.Sprint01.physicalResponse
