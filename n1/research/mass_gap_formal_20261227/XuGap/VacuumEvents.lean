import XuGap.MultipletOrbit

/-!
# The joint spectral projections of band-limited vacuum vectors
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

def JointSpectrum.select (S : JointSpectrum H) (s : Set Momentum) :=
  S.read (spectralEvent (jointVector ⁻¹' s))

omit [CompleteSpace H] in
theorem JointSpectrum.four_event (S : JointSpectrum H) {s : Set Momentum}
    (hs : MeasurableSet s) (x : H) :
    S.fourMeasure x s = ENNReal.ofReal (‖S.select s x‖^2) := by
  rw [JointSpectrum.fourMeasure,Measure.map_apply jointVector.continuous.measurable hs,
    S.event (hs.preimage jointVector.continuous.measurable)]
  rfl

def belowEnergy (E : ℝ) := {k : Momentum | k 0 ≤ E}

theorem belowEnergy_measurable (E : ℝ) : MeasurableSet (belowEnergy E) :=
  measurableSet_le (EuclideanSpace.proj 0 : Momentum →L[ℝ] ℝ).continuous.measurable measurable_const

omit [CompleteSpace H] in
theorem JointSpectrum.select_cut (S : JointSpectrum H) {s : Set Momentum}
    (hs : MeasurableSet s) (E : ℝ) :
    S.select s * S.cut E = S.select (s ∩ belowEnergy E) := by
  unfold JointSpectrum.select JointSpectrum.cut
  rw [← S.mul (spectralEvent_bounded (hs.preimage jointVector.continuous.measurable))
    (energySymbol_bounded _)]
  congr 1
  funext p
  have e : jointVector p 0 = p.1 := rfl
  by_cases h : jointVector p ∈ s <;>
    simp [spectralEvent,indicator,h,belowEnergy,e,energySymbol]

omit [CompleteSpace H] in
theorem JointSpectrum.select_below (S : JointSpectrum H) {s : Set Momentum}
    (hs : MeasurableSet s) (hb : s ⊆ belowEnergy E) :
    S.select s * S.cut E = S.select s := by
  rw [S.select_cut hs,inter_eq_left.mpr hb]

/-- The point field creates a compatible family of vectors, even when its
uncut value on the vacuum is undefined. -/
def MultipletLabels.vector (E : ℝ) : V →ₗ[ℂ] H where
  toFun v := a.read v E X.fields.vacuum
  map_add' v w := by simp only [map_add,Pi.add_apply,ContinuousLinearMap.add_apply]
  map_smul' c v := by
    simp only [map_smul,Pi.smul_apply,ContinuousLinearMap.smul_apply,RingHom.id_apply]

theorem MultipletLabels.vector_cut (he : 0 ≤ E) {T : ℝ} (h : E ≤ T) (v : V) :
    S.cut E (a.vector T v) = a.vector E v := by
  change S.cut E (a.read v T X.fields.vacuum) = a.read v E X.fields.vacuum
  rw [← a.nested v h,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    S.cut_ground X.ground he]

theorem MultipletLabels.event_eq (he : 0 ≤ E) {T : ℝ} (ht : 0 ≤ T)
    {s : Set Momentum} (hs : MeasurableSet s) (h : s ⊆ belowEnergy E)
    (h' : s ⊆ belowEnergy T) (v : V) :
    S.fourMeasure (a.vector E v) s = S.fourMeasure (a.vector T v) s := by
  rw [S.four_event hs,S.four_event hs,← a.vector_cut he (le_max_left E T),
    ← a.vector_cut ht (le_max_right E T),← ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.mul_apply,S.select_below hs h,S.select_below hs h']

#print axioms XuGap.JointSpectrum.four_event
#print axioms XuGap.belowEnergy_measurable
#print axioms XuGap.JointSpectrum.select_cut
#print axioms XuGap.JointSpectrum.select_below
#print axioms XuGap.MultipletLabels.vector_cut
#print axioms XuGap.MultipletLabels.event_eq

end XuGap
