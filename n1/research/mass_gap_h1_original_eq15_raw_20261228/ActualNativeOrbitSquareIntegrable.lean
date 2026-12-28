import XuGap.ActualNativeSquareAverage
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ→ℝ) (he : ∀ n,0≤e n) (hp : ∀ i,0<e i)
variable (D : NativeCutBlocks S e) (q : ℕ)
variable (hD : ∀ N:ℕ,∃ C:ℝ,0≤C ∧ ∀ j k i,
      ‖nativeWindowData S e D j k i‖≤C*(1+(j:ℝ)+k)^q/(1+|(j:ℝ)-k|)^N)
variable (m : ℕ) (u : ActualUltraPreHilbert U S e he)
variable (hu : ∀ i,S.cut (e i*m) (u.seq.val i)=u.seq.val i)

omit [CompleteSpace H] in
theorem actualNativeOrbit_field_continuous :
    Continuous (fun z:FourMomentum => (nativeFieldAct U S e he hp D q hD
      (nativeOrbitSmooth U S e he hp m u hu (-z)):Hilbert U S e he)) := by
  let T:=actualJointSpectrum U S e he hp
  let A:=(nativeActualLimitBlocks U S e he D).out m
  have hEq (z:FourMomentum) : (nativeFieldAct U S e he hp D q hD
      (nativeOrbitSmooth U S e he hp m u hu (-z)):Hilbert U S e he) =
      A (T.U (-z) (embed U S e he u)) := by
    change (nativeActualRapidMapFromWindows U S e he D hp q hD).value T.resolution
      (nativeOrbitSmooth U S e he hp m u hu (-z))=_
    rw [nativeActualRapidMap_aux_agreement U S e he D hp q hD m _
      (nativeOrbit_aux_fixed U S e he m u hu (-z))]
    change A (scaledTranslation U S e he (-z) (embed U S e he u))=_
    rw [actualJointSpectrum_translation]
  simp_rw [hEq]
  exact A.continuous.comp ((T.U_strong _).comp continuous_neg)

omit [CompleteSpace H] in
theorem actualNativeOrbit_square_integrable (μ : Measure FourMomentum) [IsFiniteMeasure μ] :
    Integrable (fun z=>‖nativeFieldAct U S e he hp D q hD
      (nativeOrbitSmooth U S e he hp m u hu (-z))‖^2) μ := by
  let A:=(nativeActualLimitBlocks U S e he D).out m
  refine Integrable.mono' (integrable_const ((‖A‖*‖embed U S e he u‖)^2))
    ((actualNativeOrbit_field_continuous U S e he hp D q hD m u hu).norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun z=>?_ )
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change ‖(nativeFieldAct U S e he hp D q hD (nativeOrbitSmooth U S e he hp m u hu (-z)):Hilbert U S e he)‖^2≤_
  change ‖(nativeActualRapidMapFromWindows U S e he D hp q hD).value (actualJointSpectrum U S e he hp).resolution
      (nativeOrbitSmooth U S e he hp m u hu (-z))‖^2≤_
  rw [nativeActualRapidMap_aux_agreement U S e he D hp q hD m _
      (nativeOrbit_aux_fixed U S e he m u hu (-z))]
  change ‖A (scaledTranslation U S e he (-z) (embed U S e he u))‖^2≤_
  apply pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have h := A.le_opNorm (scaledTranslation U S e he (-z) (embed U S e he u))
  exact h.trans (mul_le_mul_of_nonneg_left (by
    rw [← actualJointSpectrum_translation U S e he hp]
    exact le_of_eq ((actualJointSpectrum U S e he hp).unitary _ _)) (norm_nonneg _))

#print axioms XuGap.ActualUltraPreHilbert.actualNativeOrbit_field_continuous
#print axioms XuGap.ActualUltraPreHilbert.actualNativeOrbit_square_integrable
end ActualUltraPreHilbert
end XuGap