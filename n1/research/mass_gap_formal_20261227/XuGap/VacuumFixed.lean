import XuGap.VacuumLight

/-!
# The finite axial resolution supplies the strictly timelike projection
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap

variable {H L ι V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V]
    {S : JointSpectrum H} {X : ContinuumSector S L ι}
    {F : PointMultiplet X.fields.susy V τ} (a : MultipletLabels X F)
    {E : ℝ}

omit [CompleteSpace H] in
theorem JointSpectrum.forward_select (S : JointSpectrum H) (E : ℝ) :
    S.select (forwardCut E) = S.cut E := by
  apply S.congr (spectralEvent_bounded
    ((forwardCut_measurable E).preimage jointVector.continuous.measurable))
    (energySymbol_bounded E)
  intro p hp
  simp only [spectralEvent,indicator,mem_preimage,jointVector_forward,hp,true_and,energySymbol]

theorem MultipletLabels.forward_spectral (he : 0 ≤ E) (v : V) :
    (a.spectral v).restrict (forwardCut E) = S.fourMeasure (a.vector E v) := by
  rw [← a.spectral_cut he]
  ext s hs
  rw [Measure.restrict_apply hs,Measure.restrict_apply hs,
    a.spectral_below he (hs.inter (forwardCut_measurable E)) (fun _ h => h.2.2.1),
    a.spectral_below he (hs.inter (belowEnergy_measurable E)) inter_subset_right,
    S.four_event (hs.inter (forwardCut_measurable E)),
    S.four_event (hs.inter (belowEnergy_measurable E)),← S.select_cut hs]
  have e : S.select (s ∩ forwardCut E) = S.select s * S.select (forwardCut E) := by
    rw [JointSpectrum.select,JointSpectrum.select,JointSpectrum.select,
      ← S.mul (spectralEvent_bounded (hs.preimage jointVector.continuous.measurable))
        (spectralEvent_bounded ((forwardCut_measurable E).preimage jointVector.continuous.measurable))]
    congr 1
    funext p
    unfold spectralEvent indicator
    split_ifs <;> simp only [mem_preimage,mem_inter_iff,one_mul,zero_mul] at * <;> tauto
  rw [e,S.forward_select]

theorem MultipletLabels.cone_zero (he : 0 ≤ E) {v : V}
    (h : a.spectral v {k | massPolynomial k = 0} = 0) :
    coneRead (S.interiorCut E) X.fields.vacuum a.read E v = 0 := by
  change a.vector E v - S.interiorCut E (a.vector E v) = 0
  apply sub_eq_zero.mpr
  symm
  apply projection_fixed (S.interiorBand E).hermitian (S.interiorBand E).idem
  rw [← S.fourMeasure_total,← S.interior_mass,← a.forward_spectral he]
  exact band_of_null h

#print axioms XuGap.JointSpectrum.forward_select
#print axioms XuGap.MultipletLabels.forward_spectral
#print axioms XuGap.MultipletLabels.cone_zero

end XuGap
