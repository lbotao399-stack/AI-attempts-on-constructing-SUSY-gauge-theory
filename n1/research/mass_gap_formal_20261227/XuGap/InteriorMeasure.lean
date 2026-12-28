import XuGap.PhysicalGradient
import XuGap.TimelikeKernel

/-!
# The interior projection in the joint spectral calculus

Going from a product of energy and three-momentum to the four real
coordinates is a pushforward. The measure keeps all spectral atoms.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)


theorem JointSpectrum.square_measure {f : FourMomentum → ℂ}
    (h : BoundedSymbol f) (x : H) :
    (∫⁻ p, ENNReal.ofReal (‖f p‖^2) ∂S.μ x) = ENNReal.ofReal (‖S.read f x‖^2) := by
  letI := S.finite x
  obtain ⟨C,hc⟩ := h.2
  have hi : Integrable (fun p => ‖f p‖^2) (S.μ x) := by
    refine (integrable_const (C^2)).mono' (h.1.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hc p) _
  rw [S.square h,ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun _ => sq_nonneg _))]

def JointSpectrum.vectorMeasure (x : H) := (S.μ x).map jointVector

def setSymbol (A : Set Momentum) : FourMomentum → ℂ :=
  fun p => A.indicator (fun _ => (1:ℂ)) (jointVector p)

theorem setSymbol_bounded {A : Set Momentum} (ha : MeasurableSet A) :
    BoundedSymbol (setSymbol A) := by
  refine ⟨(measurable_const.indicator ha).comp jointVector.continuous.measurable,1,?_⟩
  intro p
  by_cases h : jointVector p ∈ A <;> simp [setSymbol,h]

theorem JointSpectrum.setMeasure {A : Set Momentum} (ha : MeasurableSet A) (x : H) :
    S.vectorMeasure x A = ENNReal.ofReal (‖S.read (setSymbol A) x‖^2) := by
  rw [vectorMeasure,Measure.map_apply jointVector.continuous.measurable ha,
    S.event (jointVector.continuous.measurable ha)]
  have h : spectralEvent (jointVector ⁻¹' A) = setSymbol A := by
    funext p
    by_cases h : jointVector p ∈ A <;> simp [spectralEvent,setSymbol,h]
  rw [h]

theorem JointSpectrum.vector_total (x : H) :
    S.vectorMeasure x univ = ENNReal.ofReal (‖x‖^2) := by
  rw [S.setMeasure MeasurableSet.univ]
  have he : setSymbol univ = fun _ => 1 := by funext p; simp [setSymbol]
  rw [he,S.one,ContinuousLinearMap.one_apply]

def JointSpectrum.interior (e : ℝ) := S.read (setSymbol (timelikeCut e))

theorem JointSpectrum.interior_band (e : ℝ) : OrthogonalBand (S.interior e) where
  contraction := by
    apply S.cost (setSymbol_bounded (timelikeCut_measurable e))
    intro p
    by_cases h : jointVector p ∈ timelikeCut e <;> simp [setSymbol,h]
  hermitian u v := by
    have h : (fun p => star (setSymbol (timelikeCut e) p)) = setSymbol (timelikeCut e) := by
      funext p
      by_cases h : jointVector p ∈ timelikeCut e <;> simp [setSymbol,h]
    rw [interior,S.starLaw (setSymbol_bounded (timelikeCut_measurable e)),h]
  idem u := by
    let h := setSymbol_bounded (timelikeCut_measurable e)
    have he : (fun p => setSymbol (timelikeCut e) p * setSymbol (timelikeCut e) p) =
        setSymbol (timelikeCut e) := by
      funext p
      by_cases h : jointVector p ∈ timelikeCut e <;> simp [setSymbol,h]
    rw [interior,← ContinuousLinearMap.mul_apply,← S.mul h h,he]

theorem JointSpectrum.interior_in (e : ℝ) :
    S.interior e * S.cut e = S.interior e := by
  rw [interior,cut,← S.mul (setSymbol_bounded (timelikeCut_measurable e)) (energySymbol_bounded e)]
  apply congrArg S.read
  funext p
  by_cases h : jointVector p ∈ timelikeCut e
  · have hp : p.1 ≤ e := h.2.1
    simp [energySymbol,hp]
  · simp [setSymbol,h]

#print axioms XuGap.JointSpectrum.square_measure
#print axioms XuGap.setSymbol_bounded
#print axioms XuGap.JointSpectrum.setMeasure
#print axioms XuGap.JointSpectrum.vector_total
#print axioms XuGap.JointSpectrum.interior_band
#print axioms XuGap.JointSpectrum.interior_in

end XuGap
