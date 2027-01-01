import ActualExperiment432
import ChargeCalibration.FreeInput
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The Separation law used in the seven free comparisons is the
actual weighted difference of the two fixed compact profiles, not an
independently chosen positive measure. -/
namespace ChargeCalibration
open GoT MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section

/-- Two fixed real nonnegative Schwartz profiles with compact supports
and a positive time separation. The same profiles appear in the
actual finite word template. -/
structure ActualFreePair where
  g gp : Test
  compact : HasCompactSupport g ∧ HasCompactSupport gp
  real_g : ∀ x, (g x).im = 0
  real_gp : ∀ x, (gp x).im = 0
  nonneg_g : ∀ x, 0 ≤ (g x).re
  nonneg_gp : ∀ x, 0 ≤ (gp x).re
  mass_g : (∫ x, (g x).re) = 1
  mass_gp : (∫ x, (gp x).re) = 1
  gap radius : ℝ
  gap_pos : 0 < gap
  radius_pos : 0 < radius
  bounds : ∀ x ∈ tsupport g, ∀ y ∈ tsupport gp,
    gap ≤ (x-y) 0 ∧ ‖x-y‖ ≤ radius

def bumpLaw (g : Test) : Measure E4 :=
  volume.withDensity (fun x => ENNReal.ofReal (g x).re)

theorem bumpLaw_univ (g : Test) (hg : ∀ x, 0 ≤ (g x).re)
    (hm : (∫ x, (g x).re) = 1) : bumpLaw g univ = 1 := by
  rw [bumpLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal g.integrable.re (Eventually.of_forall hg),hm,
    ENNReal.ofReal_one]

def bumpLawFinite (g : Test) (hg : ∀ x, 0 ≤ (g x).re)
    (hm : (∫ x, (g x).re) = 1) : IsFiniteMeasure (bumpLaw g) :=
  ⟨by rw [bumpLaw_univ g hg hm]; exact ENNReal.one_lt_top⟩

theorem bumpLaw_support (g : Test) : ∀ᵐ x ∂bumpLaw g, x ∈ tsupport g := by
  rw [bumpLaw,ae_withDensity_iff (by fun_prop)]
  filter_upwards [] with x hx
  have hne : g x ≠ 0 := by
    intro hz
    apply hx
    simp [hz]
  exact subset_closure hne

def diffMap (xy : E4 × E4) : E4 := xy.1-xy.2

theorem diffMap_measurable : Measurable diffMap := by
  unfold diffMap
  fun_prop

def differenceLaw (g gp : Test) : Measure E4 :=
  ((bumpLaw g).prod (bumpLaw gp)).map diffMap

theorem differenceLaw_univ (p : ActualFreePair) : differenceLaw p.g p.gp univ = 1 := by
  letI := bumpLawFinite p.g p.nonneg_g p.mass_g
  letI := bumpLawFinite p.gp p.nonneg_gp p.mass_gp
  rw [differenceLaw,Measure.map_apply diffMap_measurable MeasurableSet.univ,preimage_univ,
    ← univ_prod_univ,Measure.prod_prod,bumpLaw_univ p.g p.nonneg_g p.mass_g,
    bumpLaw_univ p.gp p.nonneg_gp p.mass_gp,one_mul]

theorem differenceLaw_bounds (p : ActualFreePair) :
    ∀ᵐ x ∂differenceLaw p.g p.gp, p.gap ≤ x 0 ∧ ‖x‖ ≤ p.radius := by
  letI := bumpLawFinite p.g p.nonneg_g p.mass_g
  letI := bumpLawFinite p.gp p.nonneg_gp p.mass_gp
  rw [differenceLaw,ae_map_iff diffMap_measurable.aemeasurable]
  · rw [ae_prod_iff_ae_ae]
    · filter_upwards [bumpLaw_support p.g] with x hx
      filter_upwards [bumpLaw_support p.gp] with y hy
      exact p.bounds x hx y hy
    · exact (isClosed_le continuous_const (EuclideanSpace.proj (𝕜:=ℝ) 0).continuous
        |>.inter (isClosed_le continuous_norm continuous_const)).measurableSet.preimage diffMap_measurable
  · exact (isClosed_le continuous_const (EuclideanSpace.proj (𝕜:=ℝ) 0).continuous
      |>.inter (isClosed_le continuous_norm continuous_const)).measurableSet

/-- The collaborator's abstract Separation is now the actual
difference measure of the literal two base profiles. -/
def ActualFreePair.separation (p : ActualFreePair) : Separation where
  law := differenceLaw p.g p.gp
  finite := ⟨by rw [differenceLaw_univ p]; exact ENNReal.one_lt_top⟩
  mass := by
    intro hz
    have h := differenceLaw_univ p
    rw [hz] at h
    simp only [Measure.zero_apply] at h
    exact zero_ne_one h
  gap := p.gap
  radius := p.radius
  hg := p.gap_pos
  hr := p.radius_pos
  bounds := differenceLaw_bounds p

/-- Actual product smear identity with the exact density weights.
The kernel is evaluated at x-y, not separately normalized. -/
theorem differenceLaw_integral (p : ActualFreePair) (K : E4 → ℂ)
    (hK : Measurable K) (hi : Integrable K p.separation.law) :
    ∫ z, K z ∂p.separation.law =
      ∫ x : E4, (p.g x).re • ∫ y : E4, (p.gp y).re • K (x-y) := by
  letI := bumpLawFinite p.g p.nonneg_g p.mass_g
  letI := bumpLawFinite p.gp p.nonneg_gp p.mass_gp
  have hp : Integrable (fun xy : E4 × E4 => K (diffMap xy))
      ((bumpLaw p.g).prod (bumpLaw p.gp)) :=
    hi.comp_aemeasurable diffMap_measurable.aemeasurable
  change ∫ z, K z ∂differenceLaw p.g p.gp = _
  rw [differenceLaw,integral_map diffMap_measurable.aemeasurable hK.aestronglyMeasurable,
    integral_prod _ hp]
  have hread (g : Test) (hg : ∀ x, 0 ≤ (g x).re) (f : E4 → ℂ) :
      (∫ x, f x ∂bumpLaw g) = ∫ x, (g x).re • f x := by
    rw [bumpLaw,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [ENNReal.toReal_ofReal (hg x)]
  rw [hread p.g p.nonneg_g]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [hread p.gp p.nonneg_gp]
  rfl

end
end ChargeCalibration

#print axioms ChargeCalibration.bumpLaw_univ
#print axioms ChargeCalibration.differenceLaw_bounds
#print axioms ChargeCalibration.differenceLaw_integral
