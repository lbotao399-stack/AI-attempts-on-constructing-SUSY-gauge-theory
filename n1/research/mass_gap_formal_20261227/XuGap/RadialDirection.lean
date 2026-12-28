import XuGap.GivensSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Angular measure by radial projection of Euclidean volume on the unit ball
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap


def ballVolume : Measure Momentum := volume.restrict (Metric.ball (0 : Momentum) 1)

theorem ballVolume_pos : 0 < ballVolume univ := by
  rw [ballVolume,Measure.restrict_apply_univ]
  exact Metric.measure_ball_pos volume _ one_pos

theorem ballVolume_finite : ballVolume univ < ⊤ := by
  rw [ballVolume,Measure.restrict_apply_univ]
  exact measure_ball_lt_top

theorem ballVolume_ae : ∀ᵐ w ∂ballVolume, w ≠ 0 := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp

theorem ballVolume_rotate (g : Momentum ≃ₗᵢ[ℝ] Momentum) :
    MeasurePreserving g ballVolume ballVolume := by
  have h : g ⁻¹' Metric.ball (0 : Momentum) 1 = Metric.ball (0 : Momentum) 1 := by
    ext w
    simp [Metric.mem_ball,g.norm_map]
  have a := g.measurePreserving.restrict_preimage
    (Metric.isOpen_ball (x := (0 : Momentum)) (ε := 1)).measurableSet
  rw [h] at a
  exact a

def rayVector (w : Momentum) := if w = 0 then timePole.val else ‖w‖⁻¹ • w

theorem rayVector_norm (w : Momentum) : ‖rayVector w‖ = 1 := by
  by_cases h : w = 0
  · simpa only [rayVector,if_pos h] using timePole.property
  rw [rayVector,if_neg h,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

def radialDirection (w : Momentum) : UnitSphere₃ := ⟨rayVector w,rayVector_norm w⟩

theorem radialDirection_measurable : Measurable radialDirection := by
  have e : Measurable rayVector := by
    unfold rayVector
    apply Measurable.ite (measurableSet_singleton (0 : Momentum)) measurable_const
    fun_prop
  exact e.subtype_mk

theorem radialDirection_rotate (g : Momentum ≃ₗᵢ[ℝ] Momentum) {w : Momentum} (h : w ≠ 0) :
    sphereTurn g (radialDirection w) = radialDirection (g w) := by
  apply Subtype.ext
  change g (rayVector w) = rayVector (g w)
  rw [rayVector,if_neg h,rayVector,if_neg (fun e => h (g.injective (e.trans (map_zero g).symm))),
    g.norm_map,map_smul]

#print axioms XuGap.ballVolume_pos
#print axioms XuGap.ballVolume_finite
#print axioms XuGap.ballVolume_ae
#print axioms XuGap.ballVolume_rotate
#print axioms XuGap.rayVector_norm
#print axioms XuGap.radialDirection_measurable
#print axioms XuGap.radialDirection_rotate

end XuGap
