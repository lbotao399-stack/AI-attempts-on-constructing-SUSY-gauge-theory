import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz
noncomputable section
variable {V H : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem originalU05ConeRawWordGram851 (read : V →ₗ[ℂ] H)
    (q bar P : V →ₗ[ℂ] V) (a : ℝ) (ha : 0 < a)
    (hAdj : ∀ u v : V, ⟪read (q u),read v⟫_ℂ = ⟪read u,read (bar v)⟫_ℂ)
    (hMixed : ∀ w : V, read (q (bar w)+bar (q w)) = (a:ℂ) • read (P w))
    (w : V) :
    0 ≤ (⟪read w, read (P w)⟫_ℂ).re := by
  have h := hMixed w
  rw [map_add] at h
  have hq : (⟪read w,read (bar (q w))⟫_ℂ).re = ‖read (q w)‖^2 := by
    rw [←hAdj w (q w)]
    exact (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
  have hb : (⟪read w,read (q (bar w))⟫_ℂ).re = ‖read (bar w)‖^2 := by
    rw [←inner_conj_symm]
    have hh := hAdj (bar w) w
    rw [hh]
    simp only [Complex.conj_re]
    exact (norm_sq_eq_re_inner (𝕜:=ℂ) (read (bar w))).symm
  have he := congrArg (fun y : H => (⟪read w,y⟫_ℂ).re) h
  change (⟪read w,read (q (bar w))+read (bar (q w))⟫_ℂ).re = (⟪read w,(a:ℂ) • read (P w)⟫_ℂ).re at he
  rw [inner_add_right,Complex.add_re,hb,hq,inner_smul_right] at he
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at he
  exact nonneg_of_mul_nonneg_right (by nlinarith [sq_nonneg ‖read (bar w)‖,sq_nonneg ‖read (q w)‖]) ha
theorem originalU05ConeRawSpectralRow851 {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (read : V →ₗ[ℂ] H)
    (q bar P : V →ₗ[ℂ] V) (a : ℝ) (ha : 0 < a)
    (hAdj : ∀ u v : V, ⟪read (q u),read v⟫_ℂ = ⟪read u,read (bar v)⟫_ℂ)
    (hMixed : ∀ w : V, read (q (bar w)+bar (q w)) = (a:ℂ) • read (P w))
    (w : V) (f g : X → ℝ)
    (hRead : (⟪read w,read (P w)⟫_ℂ).re = ∫ x, f x*(g x)^2 ∂μ) :
    0 ≤ ∫ x, f x*(g x)^2 ∂μ := by
  rw [←hRead]
  exact originalU05ConeRawWordGram851 read q bar P a ha hAdj hMixed w
#print axioms originalU05ConeRawWordGram851
#print axioms originalU05ConeRawSpectralRow851
end
end XuGap.NativeSchwartz
