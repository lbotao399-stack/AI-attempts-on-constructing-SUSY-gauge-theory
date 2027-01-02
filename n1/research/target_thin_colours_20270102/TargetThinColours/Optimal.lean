import TargetThinColours.Masks

/-! The constant unit mask attains the integrated bound. The supremum already ranges over masks depending on every link. -/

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
def allOnes (N : ℕ+) : Mask N := fun _ _ _ => 1

theorem one_test (β : ℝ) (hc : IsCutoff c) (t : ℝ) (U : GaugeField (N*2)) :
    test β c (allOnes N) t U = (envelope β c t U : ℂ) := by
  simp only [test,allOnes,envelope,layer,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_pow,one_mul,
    real_norm (law_pos β hc _ U)]

def admissible (N : ℕ+) (f : Mask N) : Prop :=
  (∀ j r, AEStronglyMeasurable (f j r) (gaugeMeasure (N*2))) ∧
  ∀ᵐ U ∂gaugeMeasure (N*2), ∀ j r, ‖f j r U‖ ≤ 1

theorem exact_mask (N : ℕ+) (β : ℝ) (hc : IsCutoff c) {t : ℝ} (ht : 0 ≤ t) :
    IsGreatest {b : ℝ | ∃ f : Mask N, admissible N f ∧
      ‖∫ U, test β c f t U ∂gaugeMeasure (N*2)‖ = b} (measured N β c t) := by
  constructor
  · refine ⟨allOnes N,⟨fun _ _ => aestronglyMeasurable_const,
      Filter.Eventually.of_forall (fun _ _ _ => by simp [allOnes])⟩,?_⟩
    simp_rw [one_test β hc,integral_complex_ofReal,integral_envelope N β hc]
    refine Complex.norm_of_nonneg ?_
    unfold measured amount
    exact sum_nonneg fun j _ => mul_nonneg
      (div_nonneg (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
        (Nat.cast_nonneg _)) (pow_nonneg ht j)
  · rintro _ ⟨f,⟨hf,hb⟩,rfl⟩
    exact uniform_test β hc f hf hb ht

end
end TargetThinColours

#print axioms TargetThinColours.allOnes
#print axioms TargetThinColours.one_test
#print axioms TargetThinColours.admissible
#print axioms TargetThinColours.exact_mask
