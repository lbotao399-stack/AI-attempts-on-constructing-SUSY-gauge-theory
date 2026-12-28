import XuGap.InteriorSymbols

/-!
# Interior projection as a Borel function of the original generators
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal Classical
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

def interiorIndicator (E : ℝ) (p : FourMomentum) : ℂ :=
  if jointVector p ∈ timelikeCut E then 1 else 0

theorem interiorIndicator_bounded (E : ℝ) : BoundedSymbol (interiorIndicator E) := by
  refine ⟨Measurable.ite ((timelikeCut_measurable E).preimage jointVector.continuous.measurable)
    measurable_const measurable_const,1,fun p => ?_⟩
  unfold interiorIndicator
  split <;> simp

def JointSpectrum.interiorCut (E : ℝ) := S.read (interiorIndicator E)

theorem JointSpectrum.interiorBand (E : ℝ) : OrthogonalBand (S.interiorCut E) where
  contraction := S.cost (interiorIndicator_bounded E) 1 (by
    intro p
    unfold interiorIndicator
    split <;> simp)
  hermitian x y := by
    have hs : (fun p => star (interiorIndicator E p)) = interiorIndicator E := by
      funext p
      unfold interiorIndicator
      split <;> simp
    exact (S.starLaw (interiorIndicator_bounded E) x y).trans (by rw [hs]; rfl)
  idem x := by
    change (S.read (interiorIndicator E) * S.read (interiorIndicator E)) x = _
    rw [← S.mul (interiorIndicator_bounded E) (interiorIndicator_bounded E)]
    have hs : (fun p => interiorIndicator E p * interiorIndicator E p) = interiorIndicator E := by
      funext p
      unfold interiorIndicator
      split <;> simp
    rw [hs]
    rfl

theorem JointSpectrum.interior_mass (E : ℝ) (x : H) :
    S.fourMeasure x (timelikeCut E) = ENNReal.ofReal (‖S.interiorCut E x‖^2) := by
  rw [JointSpectrum.interiorCut,← S.square_lintegral (interiorIndicator_bounded E),
    JointSpectrum.fourMeasure,Measure.map_apply jointVector.continuous.measurable
      (timelikeCut_measurable E)]
  let B := jointVector ⁻¹' timelikeCut E
  have hb : MeasurableSet B :=
    (timelikeCut_measurable E).preimage jointVector.continuous.measurable
  have e : (fun p => ENNReal.ofReal (‖interiorIndicator E p‖^2)) =
      B.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext p
    simp only [indicator,interiorIndicator,B,mem_preimage]
    split <;> simp
  rw [e,lintegral_indicator hb,setLIntegral_one]

theorem JointSpectrum.interior_nested (E : ℝ) :
    S.interiorCut E * S.cut E = S.interiorCut E := by
  unfold JointSpectrum.interiorCut JointSpectrum.cut
  rw [← S.mul (interiorIndicator_bounded E) (energySymbol_bounded E)]
  congr 1
  funext p
  by_cases hp : jointVector p ∈ timelikeCut E
  · have h : p.1 ≤ E := hp.2.1
    simp [energySymbol,h]
  simp [interiorIndicator,hp]

#print axioms XuGap.interiorIndicator_bounded
#print axioms XuGap.JointSpectrum.interiorBand
#print axioms XuGap.JointSpectrum.interior_mass
#print axioms XuGap.JointSpectrum.interior_nested

end XuGap
