import XuGap.LorentzSupport
import XuGap.SpatialSpectrum

/-!
# The joint spectral measure in the spatial box estimate
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H) {r E : ℝ}

theorem JointSpectrum.project_wave {s : Set FourMomentum} (hs : MeasurableSet s)
    (v : H) (x : FourMomentum) :
    ⟪S.read (spectralEvent s) v,S.U x v⟫_ℂ = ∫ p in s, translationWave x p ∂S.μ v := by
  have hstar : (fun p => star (spectralEvent s p)) = spectralEvent s := by
    funext p
    by_cases hp : p ∈ s <;> simp [spectralEvent,hp]
  have hmul : (fun p => spectralEvent s p * translationWave x p) =
      s.indicator (translationWave x) := by
    funext p
    by_cases hp : p ∈ s <;> simp [spectralEvent,hp]
  rw [S.starLaw (spectralEvent_bounded hs),hstar,JointSpectrum.U,
    ← ContinuousLinearMap.mul_apply,← S.mul (spectralEvent_bounded hs)
      (translationWave_bounded x),hmul,
    S.measure (show BoundedSymbol (s.indicator (translationWave x)) from
      ⟨(translationWave_bounded x).1.indicator hs,1,fun p => by
        by_cases hp : p ∈ s <;> simp [hp,translationWave_norm]⟩), integral_indicator hs]

theorem spatial_scaled_phase (r : ℝ) (x : Spatial) (p : FourMomentum) :
    translationWave (0,r • x) p = spatialPhase (r • p.2) x := by
  simp only [translationWave,timePhase,spatialPhase,real_inner_smul_left,real_inner_smul_right,
    zero_mul,zero_add,mul_one]

def JointSpectrum.spatialAt (r : ℝ) : SpatialSpectrum H where
  U x := S.U (0,r • x)
  cont v := (S.U_strong v).comp (continuous_const.prodMk (continuous_const.smul continuous_id))
  iso x := S.unitary _
  μ v := (S.μ v).map (fun p => r • p)
  finite v := by
    letI := S.finite v
    infer_instance
  P s := S.read (spectralEvent ((fun p : FourMomentum => r • p) ⁻¹' s))
  mass s hs v := by
    have hm : Measurable (fun p : FourMomentum => r • p) := (continuous_const.smul continuous_id).measurable
    rw [measureReal_def,Measure.map_apply hm hs,S.event (hs.preimage hm),
      ENNReal.toReal_ofReal (sq_nonneg _)]
  wave s hs v x := by
    have hm : Measurable (fun p : FourMomentum => r • p) := (continuous_const.smul continuous_id).measurable
    have hc : Continuous (fun p : FourMomentum => spatialPhase p.2 x) := by
      unfold spatialPhase
      fun_prop
    rw [S.project_wave (hs.preimage hm),setIntegral_map hs hc.aestronglyMeasurable hm.aemeasurable]
    simp only [spatial_scaled_phase,Prod.smul_snd]

#print axioms XuGap.JointSpectrum.project_wave
#print axioms XuGap.spatial_scaled_phase

end XuGap
