import XuGap.AxialSource

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Sector phases and the inverse Berezin determinant
-/

open MeasureTheory

variable (r : XuGap.ActualU1FiniteRegulator) (q : XuGap.ActualU1FiniteSourceRequest r)

theorem rotated_coefficient (U : r.gaugeConfig) (ha : gaugeDensity r.beta U ≠ 0) (c : ℂ)
    {k : ℕ} (f : Fin k → r.slots → ℂ) :
    leftSourceCoefficient U masslessTuning k (fun j => f j ᵥ* rotation U c) =
      leftSourceCoefficient U masslessTuning k f * Complex.exp (c * (indexValue r U:ℂ)) := by
  rw [leftSourceCoefficient,leftSourceCoefficient,rotated_word r U ha,mul_assoc]

theorem inverse_jacobian (U : r.gaugeConfig) (ha : gaugeDensity r.beta U ≠ 0) (α : ℝ) :
    ((rotation U (Complex.I * α)).det)⁻¹ =
      Complex.exp (-Complex.I * α * (indexValue r U:ℂ)) := by
  rw [rotation_det r U ha,neg_mul,neg_mul,Complex.exp_neg]

theorem rotated_source (c : ℂ) :
    XuGap.actualU1SourceFunctional r (rotateSource r q c) =
      ∫ U, sourceDensity r q U * Complex.exp (c * (indexValue r U:ℂ))
        ∂linkMeasure r.geometry.n := by
  rw [source_integral]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => rotated_density r q U c)

theorem sector_rotation (c : ℂ) (k : ℕ) (j : ℤ) (S : Set r.gaugeConfig) (hS : MeasurableSet S) :
    contribution r (rotateSource r q c) (indexSector r k j ∩ S) =
      contribution r q (indexSector r k j ∩ S) * Complex.exp (c * (j:ℂ)) := by
  unfold contribution
  rw [← integral_mul_const]
  apply setIntegral_congr_fun ((index_measurable r k j).inter hS)
  intro U hU
  rw [rotated_density,show indexValue r U = j from hU.1.2]

theorem flagged_rotation (c : ℂ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (flags : ι → Set r.gaugeConfig) (hm : ∀ i, MeasurableSet (flags i)) (h : InDomain r q) :
    XuGap.actualU1SourceFunctional r (rotateSource r q c) =
      ∑ k ∈ range (slotCount r.geometry.n + 1),
        ∑ j ∈ Icc (-(k:ℤ)) k,
          ∑ p : ι → Bool, contribution r q (indexSector r k j ∩ patternSet r flags p) *
            Complex.exp (c * (j:ℂ)) := by
  rw [native_flags r _ flags hm (rotation_domain r q c h)]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => sum_congr rfl fun p _ => ?_
  exact sector_rotation r q c k j _ (pattern_measurable r flags hm p)

#print axioms XuGap.OriginalMeasure.rotated_coefficient
#print axioms XuGap.OriginalMeasure.inverse_jacobian
#print axioms XuGap.OriginalMeasure.rotated_source
#print axioms XuGap.OriginalMeasure.sector_rotation
#print axioms XuGap.OriginalMeasure.flagged_rotation

end XuGap.OriginalMeasure
