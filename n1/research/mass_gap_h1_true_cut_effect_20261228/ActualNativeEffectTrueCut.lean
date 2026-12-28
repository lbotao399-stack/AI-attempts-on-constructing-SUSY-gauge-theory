import XuGap.ActualNativeSpatialCutBound
import XuGap.ActualEffectSpatialDomination
import XuGap.ActualNativeSquareAverage
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (hp : ∀ i, 0 < e i)
omit [CompleteSpace H] in
theorem actualUCore_nativeOrbit (m : ℕ) (u : ActualUltraPreHilbert U S e he)
    (hu : ∀ i, S.cut (e i*m) (u.seq.val i)=u.seq.val i) (z : FourMomentum) :
    actualUCore (actualJointSpectrum U S e he hp) z
      (nativeOrbitSmooth U S e he hp m u hu 0) =
      nativeOrbitSmooth U S e he hp m u hu z := by
  apply Subtype.ext
  change (actualJointSpectrum U S e he hp).U z
    (scaledTranslation U S e he 0 (embed U S e he u)) =
      scaledTranslation U S e he z (embed U S e he u)
  rw [scaledTranslation_zero,ContinuousLinearMap.one_apply,actualJointSpectrum_translation]

omit [CompleteSpace H] in
theorem nativeEffect_trueCut_bound (m : ℕ)
    (F G : Module.End ℂ (actualJointSpectrum U S e he hp).resolution.smooth)
    (h : ∀ u v : (actualJointSpectrum U S e he hp).resolution.smooth,
      ⟪(F u:Hilbert U S e he),(v:Hilbert U S e he)⟫_ℂ =
        ⟪(u:Hilbert U S e he),(G v:Hilbert U S e he)⟫_ℂ)
    (t : ℝ) (ht : 0 < t) (μ : Measure FourMomentum) [IsProbabilityMeasure μ] (C : ℝ)
    (hSquare : ∀ (u : ActualUltraPreHilbert U S e he)
      (hu : ∀ i, S.cut (e i*(m+1:ℕ)) (u.seq.val i)=u.seq.val i),
      Integrable (fun z => ‖G (nativeOrbitSmooth U S e he hp (m+1) u hu (-z))‖^2) μ ∧
      (∫ z, ‖G (nativeOrbitSmooth U S e he hp (m+1) u hu (-z))‖^2 ∂μ) ≤ C*‖embed U S e he u‖^2)
    (x : Hilbert U S e he) (hx : (actualJointSpectrum U S e he hp).cut m x=x) :
    let A := (actualFieldGraph (actualJointSpectrum U S e he hp).resolution.smooth F G
      (actualJointSpectrum U S e he hp).resolution.dense h).effect t
    0 ≤ (actualSpatialQuadratic (actualJointSpectrum U S e he hp) A μ x).re ∧
      (actualSpatialQuadratic (actualJointSpectrum U S e he hp) A μ x).re ≤ (C/t^2)*‖x‖^2 := by
  let T := actualJointSpectrum U S e he hp
  let A := (actualFieldGraph T.resolution.smooth F G T.resolution.dense h).effect t
  change 0 ≤ (actualSpatialQuadratic T A μ x).re ∧
    (actualSpatialQuadratic T A μ x).re ≤ (C/t^2)*‖x‖^2
  apply actualSpatialQuadratic_trueCutExtend U S e he hp A m μ (C/t^2) _ x hx
  intro u hu
  obtain ⟨hi,hb⟩ := hSquare u hu
  let v := nativeOrbitSmooth U S e he hp (m+1) u hu 0
  have hv : (v:Hilbert U S e he)=embed U S e he u := by
    change scaledTranslation U S e he 0 (embed U S e he u)=_
    rw [scaledTranslation_zero,ContinuousLinearMap.one_apply]
  have heq (z : FourMomentum) : actualUCore T (-z) v =
      nativeOrbitSmooth U S e he hp (m+1) u hu (-z) :=
    actualUCore_nativeOrbit U S e he hp (m+1) u hu (-z)
  have hi' : Integrable (fun z => ‖G (actualUCore T (-z) v)‖^2) μ := by
    simpa only [heq] using hi
  have hsq : (∫ z, ‖G (actualUCore T (-z) v)‖^2 ∂μ) ≤ C*‖v‖^2 := by
    change (∫ z, ‖G (actualUCore T (-z) v)‖^2 ∂μ) ≤ C*‖(v:Hilbert U S e he)‖^2
    rw [hv]
    simpa only [heq] using hb
  have hdom := actualEffect_spatial_domination T F G h t ht μ v hi' C hsq
  change 0 ≤ (actualSpatialQuadratic T A μ (v:Hilbert U S e he)).re ∧
    (actualSpatialQuadratic T A μ (v:Hilbert U S e he)).re ≤ (C/t^2)*‖(v:Hilbert U S e he)‖^2 at hdom
  rwa [hv] at hdom

#print axioms XuGap.ActualUltraPreHilbert.actualUCore_nativeOrbit
#print axioms XuGap.ActualUltraPreHilbert.nativeEffect_trueCut_bound
end ActualUltraPreHilbert
end XuGap
