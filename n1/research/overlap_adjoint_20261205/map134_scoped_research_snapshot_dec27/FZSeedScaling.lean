import XuGap.FirstDescent

/-! The sign and coefficient of the actual B-star seed when moving from
the source charge/derivative units to the phased FZ units. -/
noncomputable section
namespace XuGap

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem curl_seed_scale (p₀ p₁ q : Module.End ℂ V) (a₀ a₁ B : V)
    {α : ℂ} (hα : α ≠ 0) (h : p₀ a₁ - p₁ a₀ = q B) :
    ((-Complex.I) • p₁) ((-Complex.I * α⁻¹) • a₀) -
      ((-Complex.I) • p₀) ((-Complex.I * α⁻¹) • a₁) =
        (α • q) ((α⁻¹ * α⁻¹) • B) := by
  have hm : (-Complex.I : ℂ) * (-Complex.I * α⁻¹) = -α⁻¹ := by
    rw [← mul_assoc,neg_mul_neg,Complex.I_mul_I,neg_one_mul]
  have hq : α * (α⁻¹ * α⁻¹) = α⁻¹ := by
    rw [← mul_assoc,mul_inv_cancel₀ hα,one_mul]
  have hm' : (-Complex.I : ℂ) * α⁻¹ * (-Complex.I) = -α⁻¹ := by
    calc
      _ = (-Complex.I) * (-Complex.I * α⁻¹) := by ring
      _ = _ := hm
  have hq' : α⁻¹ * α⁻¹ * α = α⁻¹ := by
    calc
      _ = α * (α⁻¹ * α⁻¹) := by ring
      _ = _ := hq
  have hs : p₁ a₀ - p₀ a₁ = -(q B) := by rw [← h,neg_sub]
  calc
    _ = (-α⁻¹) • (p₁ a₀ - p₀ a₁) := by
      simp only [LinearMap.smul_apply,map_smul,smul_smul,hm,hm',smul_sub]
    _ = α⁻¹ • q B := by rw [hs,smul_neg,neg_smul,neg_neg]
    _ = _ := by simp only [LinearMap.smul_apply,map_smul,smul_smul,hq,hq']

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D} (F : FZ S)

/-- If the exact source fields and source charge are identified in the
phased FZ units, the source identity with opposite curl ordering gives
the normalized primitive used by PointMultiplet. -/
theorem FZ.curl_from_scaled_source
    (p₀ p₁ q : Module.End ℂ (Module.End ℂ D))
    (a₀ a₁ B : Module.End ℂ D) {α : ℂ} (hα : α ≠ 0)
    (hp₀ : S.deriv 0 0 = (-Complex.I) • p₀)
    (hp₁ : S.deriv 1 0 = (-Complex.I) • p₁)
    (ha₀ : F.a 0 0 = (-Complex.I * α⁻¹) • a₀)
    (ha₁ : F.a 1 0 = (-Complex.I * α⁻¹) • a₁)
    (hq : S.dotted 1 false = α • q)
    (he : p₀ a₁ - p₁ a₀ = q B) :
    F.curl = S.dotted 1 false ((α⁻¹ * α⁻¹) • B) := by
  rw [FZ.curl,hp₀,hp₁,ha₀,ha₁,hq]
  exact curl_seed_scale p₀ p₁ q a₀ a₁ B hα he

end
#print axioms XuGap.curl_seed_scale
#print axioms XuGap.FZ.curl_from_scaled_source
end XuGap
