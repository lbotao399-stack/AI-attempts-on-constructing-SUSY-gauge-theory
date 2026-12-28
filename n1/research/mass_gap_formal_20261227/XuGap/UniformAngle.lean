import XuGap.RadialDirection

/-!
# Normalized angular probability invariant under every real orthogonal map
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap


def angularProbability : Measure UnitSphere₃ :=
  (ballVolume univ)⁻¹ • ballVolume.map radialDirection

theorem angularProbability_prob : IsProbabilityMeasure angularProbability := by
  constructor
  rw [angularProbability,Measure.smul_apply,Measure.map_apply radialDirection_measurable
    MeasurableSet.univ,preimage_univ,smul_eq_mul]
  exact ENNReal.inv_mul_cancel ballVolume_pos.ne' ballVolume_finite.ne

theorem angularProbability_rotate (g : Momentum ≃ₗᵢ[ℝ] Momentum) :
    MeasurePreserving (sphereTurn g) angularProbability angularProbability := by
  have a := g.continuous.measurable
  have b : Measurable (sphereTurn g) :=
    (a.comp measurable_subtype_coe).subtype_mk
  apply MeasurePreserving.smul_measure
  refine ⟨b,?_⟩
  rw [Measure.map_map b radialDirection_measurable]
  have h : (sphereTurn g ∘ radialDirection) =ᵐ[ballVolume] (radialDirection ∘ g) :=
    ballVolume_ae.mono fun _ hw => radialDirection_rotate g hw
  rw [Measure.map_congr h,← Measure.map_map radialDirection_measurable a,
    (ballVolume_rotate g).map_eq]

def uniformAngle : SphereLaw :=
  ⟨angularProbability,angularProbability_prob,angularProbability_rotate⟩

#print axioms XuGap.angularProbability_prob
#print axioms XuGap.angularProbability_rotate

end XuGap
