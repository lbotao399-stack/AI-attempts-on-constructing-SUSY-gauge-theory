import Mathlib
namespace XuGap.MagneticDiracIntegralEnergy947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
variable {X E:Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (μ:Measure X)

/-- The integrated cross-plane Dirac terms vanish by the two actual
Green identities and pointwise anticommutation. This is the correct
joint energy operation; the full Dirac norm does not split pointwise. -/
theorem dirac_integrated_cross_energy
    (u D1u D2u D1D2u D2D1u:X→E)
    (h12:Integrable (fun x=>⟪D1u x,D2u x⟫_ℂ) μ)
    (h21:Integrable (fun x=>⟪D2u x,D1u x⟫_ℂ) μ)
    (hM12:Integrable (fun x=>⟪u x,D1D2u x⟫_ℂ) μ)
    (hM21:Integrable (fun x=>⟪u x,D2D1u x⟫_ℂ) μ)
    (hGreen12:(∫ x,⟪D1u x,D2u x⟫_ℂ ∂μ)=-(∫ x,⟪u x,D1D2u x⟫_ℂ ∂μ))
    (hGreen21:(∫ x,⟪D2u x,D1u x⟫_ℂ ∂μ)=-(∫ x,⟪u x,D2D1u x⟫_ℂ ∂μ))
    (hanti:∀ x,D1D2u x+D2D1u x=0)
    (hE1:Integrable (fun x=>‖D1u x‖^2) μ)
    (hE2:Integrable (fun x=>‖D2u x‖^2) μ) :
    (∫ x,‖D1u x+D2u x‖^2 ∂μ)=(∫ x,‖D1u x‖^2 ∂μ)+(∫ x,‖D2u x‖^2 ∂μ) := by
  have hM : (∫ x,⟪u x,D1D2u x⟫_ℂ ∂μ)+(∫ x,⟪u x,D2D1u x⟫_ℂ ∂μ)=0 := by
    rw [←integral_add hM12 hM21]
    simp_rw [←inner_add_right,hanti,inner_zero_right]
    simp
  have hcross : (∫ x,⟪D1u x,D2u x⟫_ℂ ∂μ)+(∫ x,⟪D2u x,D1u x⟫_ℂ ∂μ)=0 := by
    rw [hGreen12,hGreen21,←neg_add,hM,neg_zero]
  have hc : Integrable (fun x=>(⟪D1u x,D2u x⟫_ℂ+⟪D2u x,D1u x⟫_ℂ)) μ := h12.add h21
  have hz : (∫ x, (⟪D1u x,D2u x⟫_ℂ+⟪D2u x,D1u x⟫_ℂ).re ∂μ)=0 := by
    change (∫ x,RCLike.re (⟪D1u x,D2u x⟫_ℂ+⟪D2u x,D1u x⟫_ℂ) ∂μ)=0
    rw [integral_re hc,integral_add h12 h21,hcross]
    rfl
  have he (x:X) : ‖D1u x+D2u x‖^2 =
      ‖D1u x‖^2+‖D2u x‖^2+(⟪D1u x,D2u x⟫_ℂ+⟪D2u x,D1u x⟫_ℂ).re := by
    rw [norm_add_sq (𝕜:=ℂ)]
    change ‖D1u x‖^2+2*(⟪D1u x,D2u x⟫_ℂ).re+‖D2u x‖^2 =
      ‖D1u x‖^2+‖D2u x‖^2+(⟪D1u x,D2u x⟫_ℂ+⟪D2u x,D1u x⟫_ℂ).re
    have hs : (⟪D2u x,D1u x⟫_ℂ).re=(⟪D1u x,D2u x⟫_ℂ).re := inner_re_symm (𝕜:=ℂ) (D2u x) (D1u x)
    rw [Complex.add_re,hs]
    ring
  simp_rw [he]
  have hRc : Integrable (fun x=>(⟪D1u x,D2u x⟫_ℂ+⟪D2u x,D1u x⟫_ℂ).re) μ := hc.re
  have hE : Integrable (fun x=>‖D1u x‖^2+‖D2u x‖^2) μ := hE1.add hE2
  rw [integral_add hE hRc,integral_add hE1 hE2,hz,add_zero]

end
end XuGap.MagneticDiracIntegralEnergy947
#print axioms XuGap.MagneticDiracIntegralEnergy947.dirac_integrated_cross_energy
