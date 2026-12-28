import XuGap.PhysicalOdd
import XuGap.InteriorFrame

/-!
# Spatial spectral measures for the original and rescaled Hamiltonians

Time and space use the same energy projections, including on the cone.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)

theorem JointSpectrum.spatial_wave (K : Set FourMomentum) (hk : MeasurableSet K)
    (v : H) (y : Spatial) :
    ⟪S.read (spectralEvent K) v,S.U (0,y) v⟫_ℂ =
      ∫ p in K, spatialPhase p.2 y ∂S.μ v := by
  have hf := spectralEvent_bounded hk
  have h : (fun p => star (spectralEvent K p)) = spectralEvent K := by
    funext p
    by_cases hl : p ∈ K <;> simp [spectralEvent,hl]
  rw [S.starLaw hf,h,JointSpectrum.U,← ContinuousLinearMap.mul_apply,
    ← S.mul hf (translationWave_bounded _),S.measure (hf.product (translationWave_bounded _)),
    ← integral_indicator hk]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : p ∈ K <;> simp [spectralEvent,hp,translationWave,timePhase,spatialPhase]

def JointSpectrum.spatialSpec : SpatialSpectrum H where
  U y := S.U (0,y)
  cont v := (S.U_strong v).comp (continuous_const.prodMk continuous_id)
  iso y v := S.unitary _ v
  μ := S.μ
  finite := S.finite
  P K := S.read (spectralEvent K)
  mass K hk v := by rw [measureReal_def,S.event hk,ENNReal.toReal_ofReal (sq_nonneg _)]
  wave := S.spatial_wave

theorem JointSpectrum.spatial_unit :
    S.spatialSpec.P {p | p.1 ≤ 1} = S.cut 1 := by
  refine congrArg S.read ?_
  funext p
  by_cases h : p.1 ≤ 1 <;> simp [energySymbol,spectralEvent,h]

theorem JointSpectrum.spatial_subset {K : Set FourMomentum} (hk : MeasurableSet K)
    (hs : K ⊆ {p | p.1 ≤ 1}) :
    S.spatialSpec.P K * S.cut 1 = S.spatialSpec.P K := by
  change S.read (spectralEvent K) * S.read (energySymbol 1) = _
  rw [← S.mul (spectralEvent_bounded hk) (energySymbol_bounded _)]
  refine congrArg S.read ?_
  funext p
  by_cases h : p ∈ K
  · simp [energySymbol,spectralEvent,h,show p.1 ≤ 1 from hs h]
  simp [spectralEvent,h]

#print axioms XuGap.JointSpectrum.spatial_wave
#print axioms XuGap.JointSpectrum.spatial_unit
#print axioms XuGap.JointSpectrum.spatial_subset

end XuGap
