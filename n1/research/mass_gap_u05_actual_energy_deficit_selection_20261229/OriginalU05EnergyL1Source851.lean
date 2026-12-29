import XuGap.OriginalU05EnergyRecursion851

/-! Original Eq23 from one fixed-stride recursion, actual signed
 trace identity and low-deficit negativity plus exponential tail. -/
noncomputable section
open MeasureTheory Filter Topology
namespace XuGap.NativeSchwartz
variable {A:Type} [MeasurableSpace A] (μ:Measure A)
  [IsFiniteMeasure μ] (e κ H:ℕ→A→ℝ) (U E:ℕ→ℝ)
 (k:ℕ) (hk:0<k) {ρ C a b θ C0 C1:ℝ}
 (hρ:0≤ρ) (hρ':ρ<1) (hU:∀ n,0≤U n)
 (hUE:∀ n,U (n+k)≤ρ*(U n+C*E n))
 (hE:Tendsto E atTop (𝓝 0))
 (ha:0<a) (hkappa:∀ n,∀ᵐ x ∂μ,a≤κ n x∧κ n x≤b)
 (he:∀ n,Integrable (e n) μ)
 (hke:∀ n,Integrable (fun x=>κ n x*e n x) μ)
 (hkn:∀ n,Integrable (fun x=>κ n x*max (-e n x) 0) μ)
 (htrace:∀ n,|∫ x,4*κ n x*e n x ∂μ|≤U n)
 (hθ:0<θ) (hC0:0≤C0)
 (hExpInt:∀ n,Integrable (fun x=>Real.exp (θ*H n x)) μ)
 (hExp:∀ n,∫ x,Real.exp (θ*H n x) ∂μ≤C1)
 (hUpper:∀ n,∀ᵐ x ∂μ,max (-e n x) 0≤C0*Real.exp ((θ/2)*H n x))
 (hLow:∀ K ε:ℝ,0<ε→∀ᶠ n in (atTop:Filter ℕ),∀ᵐ x ∂μ,H n x≤K→max (-e n x) 0≤ε)

include hk hρ hρ' hU hUE hE ha hkappa he hke hkn htrace hθ hC0 hExpInt hExp hUpper hLow in
theorem originalU05EnergyL1_source851:
    Tendsto (fun n=>∫ x,|e n x| ∂μ) atTop (𝓝 0):=by
  have hUt:=originalU05Energy_recursion_tendsto851 U E k hk hρ hρ' hU hUE hE
  let g:=fun n x=>max (-e n x) 0
  have hg:∀ n,Integrable (g n) μ:=fun n=>(he n).neg.sup (integrable_zero A ℝ μ)
  have hgp:∀ n,∀ᵐ x ∂μ,0≤g n x:=fun n=>Eventually.of_forall fun _=>le_max_right _ _
  have hgt:=originalU05NegativeTail_tendsto851 μ H g hg hgp hθ hC0 hExpInt hExp hUpper hLow
  have hBound (n:ℕ):0≤∫ x,|e n x| ∂μ ∧ (∫ x,|e n x| ∂μ)≤
      U n/(4*a)+(1+b/a)*(∫ x,g n x ∂μ):=
    ⟨integral_nonneg fun _=>abs_nonneg _,originalU05Energy_abs_from_signed851 μ (e n) (κ n)
      ha (hkappa n) (he n) (hke n) (hkn n) (htrace n)⟩
  refine squeeze_zero (fun n=>(hBound n).1) (fun n=>(hBound n).2) ?_
  simpa [zero_div,mul_zero,add_zero] using (hUt.div_const (4*a)).add (hgt.const_mul (1+b/a))

#print axioms XuGap.NativeSchwartz.originalU05EnergyL1_source851
end XuGap.NativeSchwartz
