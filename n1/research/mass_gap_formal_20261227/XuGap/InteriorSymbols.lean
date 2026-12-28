import XuGap.MomentumMesh
import XuGap.TimelikeKernel

/-!
# The full and strictly timelike spectral sets in the same coordinates
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace XuGap

theorem jointVector_component (p : FourMomentum) (j : Fin 4) :
    jointVector p j = component j p := by
  cases j using Fin.cases with
  | zero => rw [component_zero]; rfl
  | succ j => rw [component_succ]; rfl

theorem jointVector_mass (p : FourMomentum) :
    massPolynomial (jointVector p) = p.1^2 - ‖p.2‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

theorem jointVector_forward (p : FourMomentum) (E : ℝ) :
    jointVector p ∈ forwardCut E ↔ ‖p.2‖ ≤ p.1 ∧ p.1 ≤ E := by
  change 0 ≤ p.1 ∧ p.1 ≤ E ∧ 0 ≤ massPolynomial (jointVector p) ↔ _
  rw [jointVector_mass]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨by nlinarith [norm_nonneg p.2],b⟩
  rintro ⟨h,b⟩
  exact ⟨(norm_nonneg _).trans h,b,sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) h _)⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

/-- Vector measure written in the four coordinates of the transfer calculation. -/
def JointSpectrum.fourMeasure (x : H) : Measure Momentum := (S.μ x).map jointVector

theorem JointSpectrum.square_lintegral {f : FourMomentum → ℂ} (h : BoundedSymbol f) (x : H) :
    (∫⁻ p, ENNReal.ofReal (‖f p‖^2) ∂S.μ x) = ENNReal.ofReal (‖S.read f x‖^2) := by
  letI := S.finite x
  obtain ⟨C,hC⟩ := h.2
  have hi : Integrable (fun p => ‖f p‖^2) (S.μ x) := by
    apply (integrable_const (C^2)).mono' (h.1.norm.pow_const 2).aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC p) 2
  rw [S.square h x,ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall
    fun p => sq_nonneg ‖f p‖)]

theorem JointSpectrum.fourMeasure_total (x : H) :
    S.fourMeasure x univ = ENNReal.ofReal (‖x‖^2) := by
  have hb : BoundedSymbol (fun _ => 1) := ⟨measurable_const,1,fun _ => norm_one.le⟩
  have h := S.square_lintegral hb x
  rw [JointSpectrum.fourMeasure,Measure.map_apply jointVector.continuous.measurable
    MeasurableSet.univ,preimage_univ]
  simpa [S.one] using h

#print axioms XuGap.jointVector_component
#print axioms XuGap.jointVector_mass
#print axioms XuGap.jointVector_forward
#print axioms XuGap.JointSpectrum.square_lintegral
#print axioms XuGap.JointSpectrum.fourMeasure_total

end XuGap
