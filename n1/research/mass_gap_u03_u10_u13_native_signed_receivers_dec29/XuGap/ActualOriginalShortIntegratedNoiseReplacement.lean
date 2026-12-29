import XuGap.ActualOriginalShortNoiseProduct
import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace XuGap
noncomputable section
open MeasureTheory
/-- Actual complete marked graph replacement integrated against
the SAME selected physical Gaussian/tag density (possibly complex)
on the admitted local support. A signed density is not made
positive: its absolute norm enters the true polynomial moment
budget. The actual single weak error persists after integration;
no dimension-dependent volume or extra renormalization. -/
theorem actualOriginalShortIntegratedNoiseReplacement {Ω:Type} [MeasurableSpace Ω]
    (μ:Measure Ω) (L:List ((Ω→ℂ)×(Ω→ℂ))) (ρ:Ω→ℂ) (W:Ω→ℝ) (δ:ℝ)
    (hδ:0≤δ)
    (hLocal:∀ᵐ z ∂μ,0≤W z ∧
      (∀ a∈L,‖a.1 z‖≤W z ∧ ‖a.2 z‖≤W z ∧ ‖a.1 z-a.2 z‖≤δ*W z))
    (hEnv:Integrable (fun z=>‖ρ z‖*W z^L.length) μ)
    (hF:AEStronglyMeasurable (fun z=>ρ z*(L.map (fun a=>a.1 z)).prod) μ)
    (hG:AEStronglyMeasurable (fun z=>ρ z*(L.map (fun a=>a.2 z)).prod) μ):
    ‖(∫ z,ρ z*(L.map (fun a=>a.1 z)).prod ∂μ)-
      (∫ z,ρ z*(L.map (fun a=>a.2 z)).prod ∂μ)‖≤
      δ*L.length*(∫ z,‖ρ z‖*W z^L.length ∂μ):=by
  let F:=fun z=>ρ z*(L.map (fun a=>a.1 z)).prod
  let G:=fun z=>ρ z*(L.map (fun a=>a.2 z)).prod
  have hFI:Integrable F μ:=by
    refine hEnv.mono' hF ?_
    filter_upwards [hLocal] with z h
    have hP:=actualOriginalShortNoiseProductNorm (L.map (fun a=>a.1 z)) (W z) h.1 (fun b hb=>by
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hb
      exact (h.2 a ha).1)
    simp only [List.length_map] at hP
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hP (norm_nonneg _))
  have hGI:Integrable G μ:=by
    refine hEnv.mono' hG ?_
    filter_upwards [hLocal] with z h
    have hP:=actualOriginalShortNoiseProductNorm (L.map (fun a=>a.2 z)) (W z) h.1 (fun b hb=>by
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hb
      exact (h.2 a ha).2.1)
    simp only [List.length_map] at hP
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hP (norm_nonneg _))
  change ‖(∫ z,F z ∂μ)-(∫ z,G z ∂μ)‖≤_
  rw [←integral_sub hFI hGI]
  have hBound:∀ᵐ z ∂μ,‖F z-G z‖≤δ*L.length*(‖ρ z‖*W z^L.length):=by
    filter_upwards [hLocal] with z h
    let l:=L.map (fun a=>(a.1 z,a.2 z))
    have hl:∀ a∈l,‖a.1‖≤W z ∧ ‖a.2‖≤W z ∧ ‖a.1-a.2‖≤δ*W z:=by
      intro a ha
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ha
      exact h.2 x hx
    have hp:=actualOriginalShortNoiseProductDifference l (W z) δ h.1 hδ hl
    have he:‖(L.map (fun a=>a.1 z)).prod-(L.map (fun a=>a.2 z)).prod‖≤δ*L.length*W z^L.length:=by
      simpa [l,List.map_map,Function.comp_def] using hp
    change ‖ρ z*(L.map (fun a=>a.1 z)).prod-ρ z*(L.map (fun a=>a.2 z)).prod‖≤_
    rw [←mul_sub]
    exact (norm_mul_le _ _).trans (by
      convert mul_le_mul_of_nonneg_left he (norm_nonneg (ρ z)) using 1; ring)
  have hIntegrable:=hEnv.const_mul (δ*L.length)
  have he:=norm_integral_le_of_norm_le hIntegrable hBound
  rw [integral_const_mul] at he
  exact he
#print axioms actualOriginalShortIntegratedNoiseReplacement
end
end XuGap
