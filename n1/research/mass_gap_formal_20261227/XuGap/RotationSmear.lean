import XuGap.RotationVacuum
import XuGap.InteriorFrame

/-!
# The physical time average on the unit vacuum band
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E j : ℝ} {R : Spatial ≃ₗᵢ[ℝ] Spatial} {g : L}
variable {ι : Type} [CompleteSpace H] {X : ContinuumSector S L ι} {i k : ι}
    (u : ShortSeed 1) (hi : X.fields.parity i = true)

omit [CompleteSpace H] in
theorem JointSpectrum.spatial_event (S : JointSpectrum H) (s : Set FourMomentum) :
    (S.spatialAt 1).P s = S.read (spectralEvent s) := by
  change S.read (spectralEvent ((fun p : FourMomentum => (1:ℝ) • p) ⁻¹' s)) = _
  simp only [one_smul]
  rfl

omit [CompleteSpace H] in
theorem JointSpectrum.spatial_energy (S : JointSpectrum H) :
    (S.spatialAt 1).P {p | p.1 ≤ 1} = S.cut 1 := by
  rw [S.spatial_event]
  apply congrArg S.read
  funext p
  by_cases h : p.1 ≤ 1 <;> simp [spectralEvent,energySymbol,h]

omit [CompleteSpace H] in
theorem JointSpectrum.spatial_subset_apply (S : JointSpectrum H) (s : Set FourMomentum)
    (hs : MeasurableSet s) (he : s ⊆ {p | p.1 ≤ 1}) (x : H) :
    (S.spatialAt 1).P s ((S.spatialAt 1).P {p | p.1 ≤ 1} x) = (S.spatialAt 1).P s x := by
  rw [S.spatial_energy,S.spatial_event,← ContinuousLinearMap.mul_apply,
    JointSpectrum.cut,← S.mul (spectralEvent_bounded hs) (energySymbol_bounded _)]
  have h : (fun p => spectralEvent s p * energySymbol 1 p) = spectralEvent s := by
    funext p
    by_cases hp : p ∈ s
    · simp [energySymbol,show p.1 ≤ 1 from he hp]
    simp [spectralEvent,hp]
  rw [h]

theorem ContinuumSector.spatial_smear (X : ContinuumSector S L ι) (i : ι)
    (f : ContDiffBump (0:ℝ)) :
    (S.spatialAt 1).P {p | p.1 ≤ 1} (X.oddColumn unitScale i (timeBump f) X.fields.vacuum) =
      timeAverage f (S.oddCuts X.ground unitScale).forward.U
        (originOp (X.fields.form i) 1 X.fields.vacuum) := by
  have h := X.odd_average_identity unitScale i f 0
  rw [ContinuumSector.oddAt,oddPlace,map_zero,smul_zero,S.transport_zero,
    X.odd_unit,map_zero,S.transport_zero] at h
  rw [S.spatial_energy,← ContinuousLinearMap.mul_apply]
  change (S.cut (unitScale:ℝ) * _) _ = _
  rw [h,ContinuousLinearMap.integral_apply (timeAverage_integrable f
    (clockMotion_cont _ _ _ _)),timeAverage_apply f (S.oddCuts X.ground unitScale).forward.cont]
  apply integral_congr_ae
  filter_upwards with t
  rw [ContinuousLinearMap.smul_apply,clockMotion,ContinuousLinearMap.mul_apply,
    S.clock_vacuum X.ground,ContinuousLinearMap.mul_apply]
  rfl

#print axioms XuGap.JointSpectrum.spatial_event
#print axioms XuGap.JointSpectrum.spatial_energy
#print axioms XuGap.JointSpectrum.spatial_subset_apply
#print axioms XuGap.ContinuumSector.spatial_smear

end XuGap
