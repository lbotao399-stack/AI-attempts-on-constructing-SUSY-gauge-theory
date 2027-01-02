import Mathlib

/-! The three-dimensional integral remaining after the two powers of spatial cancellation. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

def spatialPrice := ∫ z : EuclideanSpace ℝ (Fin 3), ((1+‖z‖)^5)⁻¹

theorem spatialPrice_nonneg : 0 ≤ spatialPrice :=
  integral_nonneg fun _ => by positivity

theorem spatialPrice_integrable :
    Integrable (fun z : EuclideanSpace ℝ (Fin 3) => ((1+‖z‖)^5)⁻¹) := by
  have h := integrable_one_add_norm (μ:=volume (α:=EuclideanSpace ℝ (Fin 3))) (r:=5)
    (by norm_num [finrank_euclideanSpace])
  have eq (z : EuclideanSpace ℝ (Fin 3)) :
      (1+‖z‖)^(-(5:ℝ)) = ((1+‖z‖)^5)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
    norm_cast
  simp_rw [eq] at h
  exact h

variable {h : ℝ}

theorem spatial_rescale (hh : 0 < h) (z : EuclideanSpace ℝ (Fin 3)) :
    ((h + ‖z‖)^5)⁻¹ = (h^5)⁻¹ * ((1+‖h⁻¹ • z‖)^5)⁻¹ := by
  rw [← mul_inv,← mul_pow,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),
    mul_add,mul_one,←mul_assoc,mul_inv_cancel₀ hh.ne',one_mul]

theorem spatial_integrable (hh : 0 < h) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 3) => ((h+‖z‖)^5)⁻¹) := by
  simp_rw [spatial_rescale hh]
  exact (spatialPrice_integrable.comp_smul (inv_ne_zero hh.ne')).const_mul _

theorem spatial_integral (hh : 0 < h) :
    (∫ z : EuclideanSpace ℝ (Fin 3), ((h+‖z‖)^5)⁻¹) = spatialPrice / h^2 := by
  simp_rw [spatial_rescale hh]
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume
    (fun z : EuclideanSpace ℝ (Fin 3) => ((1+‖z‖)^5)⁻¹) hh.le,
    finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul]
  unfold spatialPrice
  field_simp
  ring

#print axioms XuGap.SelectedSector.spatialPrice
#print axioms XuGap.SelectedSector.spatialPrice_nonneg
#print axioms XuGap.SelectedSector.spatialPrice_integrable
#print axioms XuGap.SelectedSector.spatial_rescale
#print axioms XuGap.SelectedSector.spatial_integrable
#print axioms XuGap.SelectedSector.spatial_integral
end XuGap.SelectedSector
