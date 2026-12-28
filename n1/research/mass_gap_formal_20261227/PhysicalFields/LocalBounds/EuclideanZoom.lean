import LocalBounds.EuclideanFrame
import LocalBounds.EuclideanCut
/-! The physical derivatives and coordinates commute with dilation
with opposite powers of the radius. This checks the scale used in
the raw shell identities. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

def Compose.euScaleMap (n : ℕ) : Z →L[ℝ] Z :=
  (euRadius n)⁻¹ • ContinuousLinearMap.id ℝ Z

def Compose.euZoom (n : ℕ) : Module.End ℂ euTest where
  toFun f := ⟨euAt n f,show ContDiff ℝ ∞ (euAt n f) from
    (eu_smooth f).comp (euScaleMap n).contDiff⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Compose.eu_scale_ne (n : ℕ) : (euRadius n:ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (eu_radius_pos n).ne'

theorem Compose.eu_zoom_d (n : ℕ) (v : Z) (f : euTest) :
    euD v (euZoom n f) = (euRadius n:ℂ)⁻¹ • euZoom n (euD v f) := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (f.val ∘ euScaleMap n) x v =
    (euRadius n:ℂ)⁻¹ * fderiv ℝ f.val (euScaleMap n x) v
  rw [fderiv_comp x (eu_differentiable f _) (euScaleMap n).differentiableAt,
    (euScaleMap n).hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ f.val _ ((euRadius n)⁻¹ • v) = _
  rw [map_smul,Complex.real_smul,Complex.ofReal_inv]

theorem Compose.eu_zoom_partial (n : ℕ) (i : euIndex) (f : euTest) :
    euPartial i (euZoom n f) = (euRadius n:ℂ)⁻¹ • euZoom n (euPartial i f) := by
  simp only [euPartial,LinearMap.smul_apply,LinearMap.sub_apply,eu_zoom_d,map_smul,map_sub]
  module

theorem Compose.eu_zoom_multiply (n : ℕ) (i : euIndex) (f : euTest) :
    euCoordinate i * euZoom n f = (euRadius n:ℂ) • euZoom n (euCoordinate i * f) := by
  apply Subtype.ext
  funext x
  change euLinear i x * euAt n f x =
    (euRadius n:ℂ) * (euLinear i ((euRadius n)⁻¹ • x) * euAt n f x)
  rw [map_smul,Complex.real_smul,Complex.ofReal_inv,← mul_assoc,← mul_assoc,
    mul_inv_cancel₀ (eu_scale_ne n),one_mul]

theorem Compose.eu_cutoff_shell (i : euIndex) : euPartial i euCutoff ∈ euAnnulus :=
  euAnnulus.smul_mem _ (euAnnulus.sub_mem (eu_cutoff_deriv _)
    (euAnnulus.smul_mem _ (eu_cutoff_deriv _)))

#print axioms XuGap.Compose.eu_scale_ne
#print axioms XuGap.Compose.eu_zoom_d
#print axioms XuGap.Compose.eu_zoom_partial
#print axioms XuGap.Compose.eu_zoom_multiply
#print axioms XuGap.Compose.eu_cutoff_shell
end XuGap
