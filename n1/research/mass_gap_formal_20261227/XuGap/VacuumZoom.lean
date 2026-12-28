import XuGap.VacuumMeasure
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Local spectral densities as limits of squared norms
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

variable (μ : Measure Momentum)

/-- One normalization and one energy cutoff for every tested vector near k. -/
def MultipletLabels.zoom (k : Momentum) (r : ℝ) : V →ₗ[ℂ] H :=
  (Real.sqrt (μ (closedBall k r)).toReal : ℂ)⁻¹ •
    ((S.select (closedBall k r)).toLinearMap.comp (a.vector (‖k‖+1)))

def MultipletLabels.density (v : V) (k : Momentum) :=
  ((a.spectral v).rnDeriv μ k).toReal

theorem MultipletLabels.density_measurable (v : V) :
    Measurable (a.density μ v) := ((a.spectral v).measurable_rnDeriv μ).ennreal_toReal

theorem MultipletLabels.zoom_sq (v : V) (k : Momentum) {r : ℝ} (hr : r ≤ 1) :
    ‖a.zoom μ k r v‖^2 = (a.spectral v (closedBall k r) / μ (closedBall k r)).toReal := by
  rw [a.spectral_below (by positivity : 0 ≤ ‖k‖ + 1) measurableSet_closedBall
    (belowEnergy_ball k hr),S.four_event measurableSet_closedBall,ENNReal.toReal_div,
    ENNReal.toReal_ofReal (sq_nonneg _)]
  simp only [MultipletLabels.zoom,LinearMap.smul_apply,LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe,norm_smul,mul_pow,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt ENNReal.toReal_nonneg,div_eq_mul_inv,
    mul_comm]

variable [IsLocallyFiniteMeasure μ]

theorem MultipletLabels.zoom_limit (v : V) :
    ∀ᵐ k ∂μ, Tendsto (fun r => ‖a.zoom μ k r v‖^2) (𝓝[>] 0) (𝓝 (a.density μ v k)) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv (a.spectral v) μ,
    (a.spectral v).rnDeriv_lt_top μ] with k h hf
  refine ((ENNReal.tendsto_toReal hf.ne).comp h).congr' ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds
    (show (0:ℝ) < 1 from zero_lt_one))] with r hr
  exact (a.zoom_sq μ v k hr).symm

theorem MultipletLabels.density_eq {v : V} (h : a.spectral v ≪ μ) :
    spectralDensity μ (a.density μ v) = a.spectral v := by
  refine (withDensity_congr_ae ?_).trans (Measure.withDensity_rnDeriv_eq _ _ h)
  filter_upwards [(a.spectral v).rnDeriv_lt_top μ] with k hk
  exact ENNReal.ofReal_toReal hk.ne

#print axioms XuGap.MultipletLabels.density_measurable
#print axioms XuGap.MultipletLabels.zoom_sq
#print axioms XuGap.MultipletLabels.zoom_limit
#print axioms XuGap.MultipletLabels.density_eq

end XuGap
