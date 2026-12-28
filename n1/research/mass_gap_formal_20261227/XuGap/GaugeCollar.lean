import Mathlib.Analysis.Quaternion
import Mathlib.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The compact one-link measure and the adjoint-overlap plaquette density

The fundamental doublet trace on unit quaternions is twice the scalar
component. The measure has total mass one. The collar constants enter
the definitions, including inside the autocorrelation integral.
-/

noncomputable section
open MeasureTheory Set Topology
open scoped Quaternion
namespace XuGap

abbrev GaugeSU := unitary ℍ

theorem gaugeUnitNorm (u : GaugeSU) : ‖(u : ℍ)‖ = 1 :=
  CStarRing.norm_coe_unitary u

scoped instance : CompactSpace GaugeSU := by
  change CompactSpace ↥(↑(unitary ℍ) : Set ℍ)
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_sphere (0 : ℍ) 1).of_isClosed_subset
  · exact (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_star) continuous_const)
  · intro u hu
    rw [Metric.mem_sphere, dist_zero_right]
    exact gaugeUnitNorm ⟨u, hu⟩

scoped instance : ContinuousInv GaugeSU where
  continuous_inv := (continuous_star.comp continuous_subtype_val).subtype_mk _

scoped instance : IsTopologicalGroup GaugeSU := {}

scoped instance : MeasurableSpace GaugeSU := borel GaugeSU

scoped instance : BorelSpace GaugeSU := ⟨rfl⟩

def linkHaar : Measure GaugeSU :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts GaugeSU)

instance : linkHaar.IsHaarMeasure := by unfold linkHaar; infer_instance

instance : IsProbabilityMeasure linkHaar where
  measure_univ := Measure.haarMeasure_self (K₀ := ⊤)

instance : linkHaar.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have h := Measure.haarMeasure_unique (linkHaar.map (· * g)) ⊤
    change linkHaar.map (· * g) = linkHaar.map (· * g) univ • linkHaar at h
    rw [Measure.map_apply (measurable_mul_const _) MeasurableSet.univ, preimage_univ,
      measure_univ, one_smul] at h
    exact h

/-- Ordinary (unnormalized) trace in the two-dimensional fundamental representation. -/
def doubletTrace (u : GaugeSU) : ℝ := 2 * (u : ℍ).re

theorem doubletTrace_continuous : Continuous doubletTrace :=
  continuous_const.mul (Quaternion.continuous_re.comp continuous_subtype_val)

theorem doubletTrace_one : doubletTrace 1 = 2 := by simp [doubletTrace]

theorem doubletTrace_cyclic (g u : GaugeSU) : doubletTrace (g * u) = doubletTrace (u * g) := by
  simp only [doubletTrace, Submonoid.coe_mul, Quaternion.mul_re]
  simp only [mul_comm]

theorem doubletTrace_conjugate (g u : GaugeSU) :
    doubletTrace (g * u * g⁻¹) = doubletTrace u := by
  rw [doubletTrace_cyclic, ← mul_assoc, inv_mul_cancel, one_mul]

theorem doubletTrace_inv (u : GaugeSU) : doubletTrace u⁻¹ = doubletTrace u := by
  change 2 * (star (u : ℍ)).re = _
  rw [Quaternion.star_re]
  rfl

theorem doubletTrace_defect (u : GaugeSU) :
    ‖(u : ℍ) - 1‖ ^ 2 = 2 - doubletTrace u := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, sub_eq_add_neg, Quaternion.normSq_add,
    Quaternion.normSq_neg, map_one, Quaternion.normSq_eq_norm_mul_self, gaugeUnitNorm,
    star_neg, star_one, mul_neg, mul_one, Quaternion.neg_re, doubletTrace]
  ring_nf

def linkCollar (u : GaugeSU) : ℝ :=
  expNegInvGlue (1 - 240 ^ 2 * (2 - doubletTrace u))

theorem linkCollar_continuous : Continuous linkCollar :=
  (expNegInvGlue.contDiff (n := 1)).continuous.comp
    (continuous_const.sub (continuous_const.mul (continuous_const.sub doubletTrace_continuous)))

theorem linkCollar_nonneg (u : GaugeSU) : 0 ≤ linkCollar u := expNegInvGlue.nonneg _

theorem linkCollar_one_pos : 0 < linkCollar 1 := by
  apply expNegInvGlue.pos_of_pos
  rw [doubletTrace_one]
  norm_num

theorem linkCollar_cap {u : GaugeSU} (h : linkCollar u ≠ 0) :
    ‖(u : ℍ) - 1‖ < 1 / 240 := by
  have h' : 0 < 1 - 240 ^ 2 * (2 - doubletTrace u) :=
    lt_of_not_ge fun hn => h (expNegInvGlue.zero_of_nonpos hn)
  rw [← doubletTrace_defect] at h'
  nlinarith

theorem linkCollar_conjugate (g u : GaugeSU) :
    linkCollar (g * u * g⁻¹) = linkCollar u := by
  simp only [linkCollar, doubletTrace_conjugate]

/-- Autocorrelation on the compact gauge group, without a division by its value at one. -/
def linkCorrelation (u : GaugeSU) : ℝ :=
  ∫ v, linkCollar v * linkCollar (u⁻¹ * v) ∂linkHaar

theorem linkCorrelation_continuous : Continuous linkCorrelation := by
  let f : GaugeSU → GaugeSU → ℝ := fun u v => linkCollar v * linkCollar (u⁻¹ * v)
  have hf : Continuous (Function.uncurry f) :=
    (linkCollar_continuous.comp continuous_snd).mul
      (linkCollar_continuous.comp (continuous_fst.inv.mul continuous_snd))
  simpa only [setIntegral_univ] using
    continuous_parametric_integral_of_continuous (μ := linkHaar) hf isCompact_univ

theorem linkCorrelation_nonneg (u : GaugeSU) : 0 ≤ linkCorrelation u :=
  integral_nonneg fun _ => mul_nonneg (linkCollar_nonneg _) (linkCollar_nonneg _)

theorem linkCorrelation_one_pos : 0 < linkCorrelation 1 := by
  simp only [linkCorrelation, inv_one, one_mul]
  have hc := linkCollar_continuous.mul linkCollar_continuous
  exact integral_pos_of_integrable_nonneg_nonzero (x := 1) hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun u => mul_nonneg (linkCollar_nonneg u) (linkCollar_nonneg u))
    (mul_pos linkCollar_one_pos linkCollar_one_pos).ne'

theorem linkCorrelation_inv (u : GaugeSU) : linkCorrelation u⁻¹ = linkCorrelation u := by
  simp only [linkCorrelation, inv_inv]
  rw [← integral_mul_left_eq_self (fun v => linkCollar v * linkCollar (u * v)) u⁻¹]
  simp only [mul_inv_cancel_left, mul_comm (linkCollar _) (linkCollar _)]

theorem linkCorrelation_conjugate (g u : GaugeSU) :
    linkCorrelation (g * u * g⁻¹) = linkCorrelation u := by
  let F : GaugeSU → ℝ := fun v => linkCollar v * linkCollar ((g * u * g⁻¹)⁻¹ * v)
  change (∫ v, F v ∂linkHaar) = _
  rw [← integral_mul_left_eq_self F g, ← integral_mul_right_eq_self (fun v => F (g * v)) g⁻¹]
  unfold linkCorrelation
  apply integral_congr_ae
  filter_upwards with v
  dsimp only [F]
  rw [← mul_assoc, linkCollar_conjugate,
    show (g * u * g⁻¹)⁻¹ * (g * v * g⁻¹) = g * (u⁻¹ * v) * g⁻¹ by
      simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left],
    linkCollar_conjugate]

theorem linkCorrelation_cap {u : GaugeSU} (h : linkCorrelation u ≠ 0) :
    ‖(u : ℍ) - 1‖ < 1 / 120 := by
  obtain ⟨v, hv⟩ : ∃ v, linkCollar v * linkCollar (u⁻¹ * v) ≠ 0 := by
    by_contra! hz
    apply h
    simp only [linkCorrelation, hz, integral_zero]
  have ha := linkCollar_cap (left_ne_zero_of_mul hv)
  have hb := linkCollar_cap (right_ne_zero_of_mul hv)
  calc
    _ = ‖((u : ℍ) - 1) * ↑(u⁻¹ * v)‖ := by
      rw [norm_mul, gaugeUnitNorm, mul_one]
    _ = ‖(v : ℍ) - ↑(u⁻¹ * v)‖ := by
      rw [sub_mul, one_mul, ← Submonoid.coe_mul, mul_inv_cancel_left]
    _ ≤ ‖(v : ℍ) - 1‖ + ‖↑(u⁻¹ * v) - (1 : ℍ)‖ := by
      simpa only [dist_eq_norm, norm_sub_rev (1 : ℍ)] using
        dist_triangle (v : ℍ) 1 ↑(u⁻¹ * v)
    _ < 1 / 120 := by linarith

/-- Literal fundamental Wilson factor times the smooth autocorrelation. -/
def faceWeight (β : ℝ) (u : GaugeSU) : ℝ :=
  Real.exp (β / 2 * doubletTrace u) * linkCorrelation u

theorem faceWeight_continuous (β : ℝ) : Continuous (faceWeight β) :=
  (continuous_const.mul doubletTrace_continuous).rexp.mul linkCorrelation_continuous

theorem faceWeight_nonneg (β : ℝ) (u : GaugeSU) : 0 ≤ faceWeight β u :=
  mul_nonneg (Real.exp_pos _).le (linkCorrelation_nonneg _)

theorem faceWeight_one_pos (β : ℝ) : 0 < faceWeight β 1 :=
  mul_pos (Real.exp_pos _) linkCorrelation_one_pos

theorem faceWeight_conjugate (β : ℝ) (g u : GaugeSU) :
    faceWeight β (g * u * g⁻¹) = faceWeight β u := by
  simp only [faceWeight, doubletTrace_conjugate, linkCorrelation_conjugate]

theorem faceWeight_inv (β : ℝ) (u : GaugeSU) : faceWeight β u⁻¹ = faceWeight β u := by
  simp only [faceWeight, doubletTrace_inv, linkCorrelation_inv]

theorem faceWeight_cap {β : ℝ} {u : GaugeSU} (h : faceWeight β u ≠ 0) :
    ‖(u : ℍ) - 1‖ < 1 / 120 :=
  linkCorrelation_cap (right_ne_zero_of_mul h)

end XuGap

#print axioms XuGap.gaugeUnitNorm
#print axioms XuGap.doubletTrace_continuous
#print axioms XuGap.doubletTrace_one
#print axioms XuGap.doubletTrace_cyclic
#print axioms XuGap.doubletTrace_conjugate
#print axioms XuGap.doubletTrace_inv
#print axioms XuGap.doubletTrace_defect
#print axioms XuGap.linkCollar_continuous
#print axioms XuGap.linkCollar_nonneg
#print axioms XuGap.linkCollar_one_pos
#print axioms XuGap.linkCollar_cap
#print axioms XuGap.linkCollar_conjugate
#print axioms XuGap.linkCorrelation_continuous
#print axioms XuGap.linkCorrelation_nonneg
#print axioms XuGap.linkCorrelation_one_pos
#print axioms XuGap.linkCorrelation_inv
#print axioms XuGap.linkCorrelation_conjugate
#print axioms XuGap.linkCorrelation_cap
#print axioms XuGap.faceWeight_continuous
#print axioms XuGap.faceWeight_nonneg
#print axioms XuGap.faceWeight_one_pos
#print axioms XuGap.faceWeight_conjugate
#print axioms XuGap.faceWeight_inv
#print axioms XuGap.faceWeight_cap
