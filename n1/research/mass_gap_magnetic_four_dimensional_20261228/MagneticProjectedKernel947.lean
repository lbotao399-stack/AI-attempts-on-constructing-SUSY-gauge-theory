import XuGap.MagneticProjectedPlane947
import XuGap.MagneticProductFrame947
import XuGap.MagneticKernelProjection947
namespace XuGap.MagneticProjectedKernel947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators ENNReal
open XuGap.MagneticSectionHilbert947 XuGap.MagneticGroundProjection947
open XuGap.MagneticGroundFrame947 XuGap.MagneticProductFrame947 XuGap.MagneticProjectedPlane947
open XuGap.MagneticKernelProjection947 XuGap.MagneticLandauNormIdentity947

/-- One-plane normalized integral kernel is exactly the existing physical
projection in the original section space. Both use the SAME normalization
and field order. -/
theorem projected_kernel_eq (m:ℕ) (hm:0 < m) (v:sectionSpace m) (z:Rect) :
    kernelProj magMeasure (φ m hm) v.1 z=projectU m hm v z.1 z.2 := by
  unfold kernelProj projectU
  apply Finset.sum_congr rfl
  intro r hr
  let c : ℂ := (((Real.sqrt (groundNormSq m))⁻¹:ℝ):ℂ)
  have hreal : star c=c := by unfold c; rw [Complex.star_def,Complex.conj_ofReal]
  have hc : c*c=(groundNormSq m:ℂ)⁻¹ := by
    unfold c
    have hh := groundNormSq_pos m hm
    have hs : Real.sqrt (groundNormSq m) ≠0 := (Real.sqrt_pos.mpr hh).ne'
    have hs' := Real.sq_sqrt hh.le
    norm_cast
    field_simp
  have hφ : φ m hm r z=c*ground m r z.1 z.2 := rfl
  have hcoeff : (∫ t,star (φ m hm r t)*v.1 t ∂magMeasure) =
      c*⟪magLinear m (groundSection m hm r),magLinear m v⟫_ℂ := by
    rw [←coefficient_inner magMeasure (φ m hm r) v.1
      (section_memLp m (normalizedSection m hm r)) (section_memLp m v)]
    change ⟪magLinear m (normalizedSection m hm r),magLinear m v⟫_ℂ=_
    rw [normalizedSection_Lp]
    unfold groundUnit
    change ⟪c • magLinear m (groundSection m hm r),magLinear m v⟫_ℂ=_
    rw [inner_smul_left]
    change star c * _ = _
    rw [hreal]
  rw [hφ,hcoeff]
  unfold coefficients
  rw [show c*ground m r z.1 z.2*(c*⟪magLinear m (groundSection m hm r),magLinear m v⟫_ℂ)=
      (c*c)*⟪magLinear m (groundSection m hm r),magLinear m v⟫_ℂ*ground m r z.1 z.2 by ring,hc,div_eq_mul_inv]
  ring

/-- The actual normalized theta frame in each plane has precisely the
L² orthonormality needed by the common kernel theorem. -/
theorem projected_kernel_frame_orth (m:ℕ) (hm:0 < m) :
    Orthonormal ℂ (fun r:Fin m=>(section_memLp m (normalizedSection m hm r)).toLp (φ m hm r)) := by
  change Orthonormal ℂ (fun r=>magLinear m (normalizedSection m hm r))
  simp_rw [normalizedSection_Lp]
  exact groundUnit_orthonormal m hm

end
end XuGap.MagneticProjectedKernel947
#print axioms XuGap.MagneticProjectedKernel947.projected_kernel_eq
#print axioms XuGap.MagneticProjectedKernel947.projected_kernel_frame_orth
