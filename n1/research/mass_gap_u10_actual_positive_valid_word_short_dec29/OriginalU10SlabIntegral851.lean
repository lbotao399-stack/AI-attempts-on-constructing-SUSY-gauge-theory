import XuGap.OriginalU10SlabPhysicalRead851
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] [MeasurableSpace X]
 (μ:Measure X) (f:X→ℂ) (K:X→H→L[ℂ]H)
 (hI:∀ v:H,Integrable (fun x=>f x • K x v) μ)
 (W:ℝ) (hW:Integrable (fun x=>W*‖f x‖) μ)
 (hK:∀ᵐ x ∂μ,‖K x‖ ≤ W)
include hI in
/-- Integrate the original physical slab on each output vector, not in
operator-norm topology. This is the actual bounded weak slab. -/
def originalU10SlabIntegralLinear851:H→ₗ[ℂ]H where
  toFun v:=∫ x,f x • K x v ∂μ
  map_add' u v:=by
    simp only [map_add,smul_add]
    exact integral_add (hI u) (hI v)
  map_smul' c v:=by
    simp only [map_smul,smul_smul,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_comm (f _) c,←smul_smul]
    exact integral_smul c _

include hI hW hK in
/-- Uniform point heat bound times compact profile L1 controls the true
integrated operator, for all states and without an operator-norm
measurability assumption on the point translations. -/
def originalU10SlabIntegral851:H→L[ℂ]H:=
  (originalU10SlabIntegralLinear851 μ f K hI).mkContinuous
    (∫ x,W*‖f x‖ ∂μ) (by
      intro v
      change ‖∫ x,f x • K x v ∂μ‖≤(∫ x,W*‖f x‖ ∂μ)*‖v‖
      rw [←integral_mul_const]
      refine norm_integral_le_of_norm_le (hW.mul_const _) ?_
      filter_upwards [hK] with x hx
      rw [norm_smul]
      calc
        ‖f x‖*‖K x v‖ ≤ ‖f x‖*(‖K x‖*‖v‖):=mul_le_mul_of_nonneg_left ((K x).le_opNorm v) (norm_nonneg _)
        _ ≤ ‖f x‖*(W*‖v‖):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (norm_nonneg _)) (norm_nonneg _)
        _ = (W*‖f x‖)*‖v‖:=by ring)

include hI hW hK in
theorem originalU10SlabIntegral_read851 (u v:H):
    ⟪u,originalU10SlabIntegral851 μ f K hI W hW hK v⟫_ℂ=
      ∫ x,f x*⟪u,K x v⟫_ℂ ∂μ:=by
  change innerSL ℂ u (∫ x,f x • K x v ∂μ)=_
  rw [←(innerSL ℂ u).integral_comp_comm (hI v)]
  simp only [Function.comp_apply,map_smul,smul_eq_mul,innerSL_apply]
#print axioms originalU10SlabIntegral_read851
end
end XuGap.NativeSchwartz
