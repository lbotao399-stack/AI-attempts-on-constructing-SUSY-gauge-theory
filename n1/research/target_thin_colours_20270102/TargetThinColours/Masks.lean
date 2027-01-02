import TargetThinColours.Envelope

/-! All coefficient masks may depend measurably on the whole link configuration. This result is restricted to the resolved complete-pair observables. -/

namespace TargetThinColours
noncomputable section
open Finset Filter MeasureTheory TargetMassCoefficients
open Paper hiding word factors
open YM.CF YM.Lattice YM.CF.Lat TargetWardResponse
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
open TargetThinCollisions TargetThinSinglets TargetLocalPairMass TargetDistinctPairContacts TargetOccupationCoefficients
open Classical
variable {j : ℕ}
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
abbrev Mask (N : ℕ+) := (n : ℕ) → (Fin n → Root N) → GaugeField (N*2) → ℂ

def test (β : ℝ) (c : SU2 → ℝ) (f : Mask N) (t : ℝ) (U : GaugeField (N*2)) : ℂ :=
  ∑ j ∈ range ((nativePoly N β c true).natDegree + 1),
    ((∑ r : Fin j → Root N, (multiplicity r : ℂ) * (f j r U * law β c r U)) /
         (j.factorial : ℂ)) * (t:ℂ)^j

theorem test_le (β : ℝ) (c : SU2 → ℝ) (f : Mask N)
    (U : GaugeField (N*2)) (hf : ∀ j r, ‖f j r U‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖test β c f t U‖ ≤ envelope β c t U := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul,norm_div,norm_pow,Complex.norm_of_nonneg ht,Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht j)
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (Nat.cast_nonneg _)
  refine sum_le_sum fun r _ => ?_
  rw [norm_mul,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hf j r))
    (Nat.cast_nonneg _)

theorem test_int (β : ℝ) (hc : IsCutoff c) (f : Mask N)
    (hf : ∀ j r, AEStronglyMeasurable (f j r) (gaugeMeasure (N*2)))
    (hb : ∀ᵐ U ∂gaugeMeasure (N*2), ∀ j r, ‖f j r U‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (test β c f t) (gaugeMeasure (N*2)) := by
  refine (envelope_int N β hc t).mono' ?_ (hb.mono (fun U hu => test_le β c f U hu ht))
  unfold test
  refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
  simp only [div_eq_mul_inv]
  refine AEStronglyMeasurable.mul_const (AEStronglyMeasurable.mul_const ?_ _) _
  refine Finset.aestronglyMeasurable_fun_sum _ fun r _ => ?_
  exact ((hf j r).mul (law_integrable β hc r).aestronglyMeasurable).const_mul _

theorem uniform_test (β : ℝ) (hc : IsCutoff c) (f : Mask N)
    (hf : ∀ j r, AEStronglyMeasurable (f j r) (gaugeMeasure (N*2)))
    (hb : ∀ᵐ U ∂gaugeMeasure (N*2), ∀ j r, ‖f j r U‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ U, test β c f t U ∂gaugeMeasure (N*2)‖ ≤ measured N β c t := by
  rw [← integral_envelope N β hc]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact integral_mono_ae (test_int β hc f hf hb ht).norm (envelope_int N β hc t)
    (hb.mono fun U h => test_le β c f U h ht)

end
end TargetThinColours

#print axioms TargetThinColours.Mask
#print axioms TargetThinColours.test
#print axioms TargetThinColours.test_le
#print axioms TargetThinColours.test_int
#print axioms TargetThinColours.uniform_test
