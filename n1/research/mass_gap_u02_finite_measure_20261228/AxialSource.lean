import XuGap.PhysicalCongruence
import XuGap.AxialSymmetry
import XuGap.OriginalDecomposition

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Axial change of variables in each original source polynomial
-/

open scoped Matrix.L2OpNorm

variable (r : XuGap.ActualU1FiniteRegulator) (q : XuGap.ActualU1FiniteSourceRequest r)

def rotateSource (c : ℂ) : XuGap.ActualU1FiniteSourceRequest r :=
  ⟨q.degree, fun U j => q.rows U j ᵥ* rotation U c⟩

theorem rotation_det (U : r.gaugeConfig) (ha : gaugeDensity r.beta U ≠ 0) (c : ℂ) :
    (rotation U c).det = Complex.exp (c * (indexValue r U:ℂ)) := by
  rw [rotation,hermitian_exp_det _ (axial_star U r.beta ha),axial_index r U ha]

theorem rotated_word (U : r.gaugeConfig) (ha : gaugeDensity r.beta U ≠ 0) (c : ℂ)
    {k : ℕ} (f : Fin k → r.slots → ℂ) :
    fieldWord U masslessTuning k (fun j => f j ᵥ* rotation U c) =
      fieldWord U masslessTuning k f * Complex.exp (c * (indexValue r U:ℂ)) := by
  have h := source_congruence (majoranaMatrix U masslessTuning) (rotation U c)
    (skew_majorana r.beta U _ ha) f
  rw [rotation_invariance U r.beta ha,rotation_det r U ha] at h
  exact h

theorem rotated_density (U : r.gaugeConfig) (c : ℂ) :
    sourceDensity r (rotateSource r q c) U =
      sourceDensity r q U * Complex.exp (c * (indexValue r U:ℂ)) := by
  by_cases h : gaugeDensity r.beta U = 0
  · rw [source_zero_off r _ U h,source_zero_off r _ U h,zero_mul]
  simp only [sourceDensity,rotateSource,rotated_word r U h]
  ring

theorem rotation_domain (c : ℂ) (h : InDomain r q) : InDomain r (rotateSource r q c) := by
  intro j
  obtain ⟨F,hF,H⟩ := h j
  have hc : Continuous (fun U => NormedSpace.exp ℂ (c • axialExtension r U)) :=
    NormedSpace.exp_continuous.comp (continuous_const.smul (axialExtension_continuous r))
  refine ⟨fun U => F U ᵥ* NormedSpace.exp ℂ (c • axialExtension r U),?_,?_⟩
  · apply continuous_pi
    intro i
    apply continuous_finset_sum
    intro a _
    exact ((continuous_apply a).comp hF).mul
      ((continuous_apply i).comp ((continuous_apply a).comp hc))
  · intro U ha
    simp only [rotateSource,rotation,H U ha,axialExtension_eq r U ha]

#print axioms XuGap.OriginalMeasure.rotation_det
#print axioms XuGap.OriginalMeasure.rotated_word
#print axioms XuGap.OriginalMeasure.rotated_density
#print axioms XuGap.OriginalMeasure.rotation_domain

end XuGap.OriginalMeasure
