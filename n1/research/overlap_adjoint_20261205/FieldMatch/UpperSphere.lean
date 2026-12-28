import EuclideanDifferential
import XuGap.HookTransfer

/-!
# Ordering the two physical sites on the unit sphere

The vector supplied by the sphere runs from the minus site to
the plus site. The spatial phase in the middle product uses the
opposite displacement after ordering. The reflection preserves
the normalized angular law.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500


def spatial_reflection : Momentum ≃ₗᵢ[ℝ] Momentum :=
  (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 4) (1:ℝ)}).reflection

theorem reflected_axis (w : Momentum) (i : Fin 4) :
    spatial_reflection w i = if i = 0 then w i else -w i := by
  rw [spatial_reflection,Submodule.reflection_singleton_apply]
  fin_cases i <;> simp [EuclideanSpace.norm_single,EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right,EuclideanSpace.single_apply]
  ring

def ordered_coordinates (t : ℝ) : Momentum →L[ℝ] FourMomentum :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => splitPosition (Real.exp (-t) • spatial_reflection w)
      map_add' := by intro x y; rw [map_add,smul_add]; rfl
      map_smul' := by
        intro c x
        rw [map_smul,smul_comm,RingHom.id_apply]
        rfl }

theorem ordered_components (t : ℝ) (w : Momentum) :
    ordered_coordinates t w = (Real.exp (-t) * w 0, -Real.exp (-t) • (splitPosition w).2) := by
  change splitPosition (Real.exp (-t) • spatial_reflection w) = _
  apply Prod.ext
  · change Real.exp (-t) * spatial_reflection w 0 = _
    rw [reflected_axis,if_pos rfl]
  ext i
  change Real.exp (-t) * spatial_reflection w i.succ = -Real.exp (-t) * w i.succ
  rw [reflected_axis,if_neg (Fin.succ_ne_zero i)]
  ring

theorem upper_position (t : ℝ) {w : Momentum} (hw : 0 < w 0) :
    pair_position t (spatial_reflection w) = ordered_coordinates t w := by
  have h : ¬spatial_reflection w 0 < 0 := by simpa [reflected_axis] using hw.le
  rw [pair_position,if_neg h]
  rfl

theorem reflected_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Momentum → E) (h : AEStronglyMeasurable f direction_law) :
    (∫ w, f (spatial_reflection w) ∂direction_law) = ∫ w, f w ∂direction_law := by
  have m : AEStronglyMeasurable f (direction_law.map spatial_reflection) := by
    rwa [direction_invariant]
  rw [← integral_map spatial_reflection.continuous.measurable.aemeasurable m,
    direction_invariant]

structure SphereArc where
  w : ℝ → Momentum
  unit : ∀ s ∈ Icc (0:ℝ) 1, ‖w s‖ = 1
  upper : ∀ s ∈ Icc (0:ℝ) 1, 0 < w s 0
  smooth : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 w s

def SphereArc.point (a : SphereArc) (t : ℝ) (s : ℝ) := ordered_coordinates t (a.w s)

def SphereArc.velocity (a : SphereArc) (t : ℝ) (s : ℝ) := ordered_coordinates t (deriv a.w s)

variable (a : SphereArc) (t : ℝ) {s : ℝ}

theorem SphereArc.positive (hs : s ∈ Icc (0:ℝ) 1) : 0 < (a.point t s).1 := by
  rw [SphereArc.point,ordered_components]
  exact mul_pos (Real.exp_pos _) (a.upper s hs)

theorem SphereArc.derivative (hs : s ∈ Icc (0:ℝ) 1) :
    HasDerivAt (a.point t) (a.velocity t s) s :=
  (ordered_coordinates t).hasFDerivAt.comp_hasDerivAt s
    ((a.smooth s hs).differentiableAt le_rfl).hasDerivAt

theorem SphereArc.continuous_speed (hs : s ∈ Icc (0:ℝ) 1) :
    ContinuousAt (a.velocity t) s := by
  have c := ((a.smooth s hs).fderiv_right (m := 0) (by simp)).continuousAt
  have b : ContinuousAt (deriv a.w) s :=
    ((continuous_id (X := ℝ →L[ℝ] Momentum)).clm_apply (continuous_const (y := (1:ℝ)))
      ).continuousAt.comp c
  exact (ordered_coordinates t).continuous.continuousAt.comp b

#print axioms XuGap.EnergyUnits.reflected_axis
#print axioms XuGap.EnergyUnits.ordered_components
#print axioms XuGap.EnergyUnits.upper_position
#print axioms XuGap.EnergyUnits.reflected_integral
#print axioms XuGap.EnergyUnits.SphereArc.positive
#print axioms XuGap.EnergyUnits.SphereArc.derivative
#print axioms XuGap.EnergyUnits.SphereArc.continuous_speed
end EnergyUnits
end XuGap
