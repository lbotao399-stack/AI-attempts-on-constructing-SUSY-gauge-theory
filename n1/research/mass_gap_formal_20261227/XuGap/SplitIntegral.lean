import XuGap.CompactScale
import XuGap.MomentumMesh

/-!
# Lebesgue measure under the time-space split and physical dilation
-/
noncomputable section
open Filter Topology Set
open scoped ContDiff ENat
namespace XuGap

open MeasureTheory

def positionEquiv : Momentum ≃ᵐ FourMomentum :=
  (EuclideanSpace.measurableEquiv (Fin 4)).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (EuclideanSpace.measurableEquiv (Fin 3)).symm))

theorem positionEquiv_volume : MeasurePreserving positionEquiv := by
  have hs := (EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)).symm _
  have hp := (MeasurePreserving.id (volume : Measure ℝ)).prod hs
  exact (hp.comp (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)).comp
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 4))

theorem positionEquiv_apply (x : Momentum) : positionEquiv x = splitPosition x := by
  apply Prod.ext
  · rfl
  ext i
  change x ((0 : Fin 4).succAbove i) = x i.succ
  simp

theorem positionEquiv_symm (x : FourMomentum) : positionEquiv.symm x = jointVector x := by
  apply positionEquiv.injective
  rw [MeasurableEquiv.apply_symm_apply,positionEquiv_apply]
  rfl

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem spacetime_integral {f : Momentum → G} (hf : Integrable f) :
    (∫ x, f x) = ∫ t : ℝ, ∫ y : Spatial, f (jointVector (t,y)) := by
  have he := positionEquiv_volume.symm _
  have hi := (he.integrable_comp hf.aestronglyMeasurable).mpr hf
  rw [← he.integral_comp' f,show (volume : Measure FourMomentum) =
    (volume : Measure ℝ).prod (volume : Measure Spatial) from rfl,
    integral_prod (fun z => f (positionEquiv.symm z)) hi]
  simp_rw [positionEquiv_symm]

theorem dilated_integral {f : Momentum → G} (hf : Integrable f) {E : ℝ} (he : 0 < E) :
    (∫ z, f z) = ∫ t : ℝ, ∫ y : Spatial, (E⁻¹)^4 • f (E⁻¹ • jointVector (t,y)) := by
  have hi := (integrable_comp_smul_iff volume f (inv_ne_zero he.ne')).mpr hf
  have h := (volume : Measure Momentum).integral_comp_smul_of_nonneg f E⁻¹
    (hR := by positivity)
  have hn : Module.finrank ℝ Momentum = 4 := by simp [Momentum,finrank_euclideanSpace]
  rw [hn,spacetime_integral hi] at h
  simp_rw [integral_smul]
  rw [h,smul_inv_smul₀ (by positivity : (E⁻¹)^4 ≠ 0)]

#print axioms XuGap.positionEquiv_volume
#print axioms XuGap.positionEquiv_apply
#print axioms XuGap.positionEquiv_symm
#print axioms XuGap.spacetime_integral
#print axioms XuGap.dilated_integral

end XuGap
