import XuGap.OriginalU05EnergyUniformRecursion851

/-! Actual uniform original cutoff-shift source for Eq23.
 E_i is the sup of the literal negative energy densities, not
 an unrelated driving error. U_i is the sup of the same period
 deficit trace-ratio bound. -/
noncomputable section
open MeasureTheory Filter Topology Set
namespace XuGap.NativeSchwartz
variable {A:Type} [MeasurableSpace A] (μ:Measure A) [IsFiniteMeasure μ]
 (e κ H:ℕ→ℕ→A→ℝ) (u:ℕ→ℕ→ℝ)
 (k:ℕ) (hk:0<k) {ρ C a b θ C0 C1:ℝ}
 (hρ:0≤ρ) (hρ':ρ<1)
 (hu:∀ i l,0≤u i l)
 (hBase:∀ i<k,∃ B:ℝ,∀ l,u i l≤B)
 (ha:0<a) (hb:0≤b)
 (hkappa:∀ i l,∀ᵐ x ∂μ,a≤κ i l x∧κ i l x≤b)
 (he:∀ i l,Integrable (e i l) μ)
 (hke:∀ i l,Integrable (fun x=>κ i l x*e i l x) μ)
 (hkn:∀ i l,Integrable (fun x=>κ i l x*max (-e i l x) 0) μ)
 (htrace:∀ i l,|∫ x,4*κ i l x*e i l x ∂μ|≤u i l)
 (hθ:0<θ) (hC0:0≤C0)
 (hExpInt:∀ i l,Integrable (fun x=>Real.exp (θ*H i l x)) μ)
 (hExp:∀ i l,∫ x,Real.exp (θ*H i l x) ∂μ≤C1)
 (hUpper:∀ i l,∀ᵐ x ∂μ,max (-e i l x) 0≤C0*Real.exp ((θ/2)*H i l x))
 (hLow:∀ K ε:ℝ,0<ε→∀ᶠ i in (atTop:Filter ℕ),∀ l,∀ᵐ x ∂μ,H i l x≤K→max (-e i l x) 0≤ε)

def originalU05EnergyNegSup851 (i:ℕ):ℝ:=
  sSup (range fun l=>∫ x,max (-e i l x) 0 ∂μ)

variable (hRec:∀ i l,u (i+k) l≤ρ*(u i (l+1)+C*originalU05EnergyNegSup851 μ e i))

include he hθ hC0 hExpInt hExp hUpper in
theorem originalU05EnergyNeg_finite851 (i:ℕ):
    BddAbove (range fun l=>∫ x,max (-e i l x) 0 ∂μ):=by
  refine ⟨C0*C1+(μ Set.univ).toReal*C0,?_⟩
  intro y hy
  rcases hy with ⟨l,rfl⟩
  have hh:∀ᵐ x ∂μ,max (-e i l x) 0≤C0*Real.exp (θ*H i l x)+C0:=by
    filter_upwards [hUpper i l] with x hx
    by_cases h:0≤H i l x
    · have hm:Real.exp (θ/2*H i l x)≤Real.exp (θ*H i l x):=
        Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hθ.le h])
      exact (hx.trans (mul_le_mul_of_nonneg_left hm hC0)).trans (le_add_of_nonneg_right hC0)
    · have hm:Real.exp (θ/2*H i l x)≤1:=by
        rw [←Real.exp_zero];apply Real.exp_le_exp.mpr
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hθ.le (le_of_not_ge h)]
      exact ((hx.trans (mul_le_mul_of_nonneg_left hm hC0)).trans_eq (mul_one _)).trans
        (le_add_of_nonneg_left (mul_nonneg hC0 (Real.exp_nonneg _)))
  have h1:Integrable (fun x=>C0*Real.exp (θ*H i l x)) μ:=(hExpInt i l).const_mul C0
  have h2:Integrable (fun _:A=>C0) μ:=integrable_const _
  have hg:Integrable (fun x=>max (-e i l x) 0) μ:=(he i l).neg.sup (integrable_zero A ℝ μ)
  have hi:=integral_mono_ae hg (h1.add h2) hh
  change (∫ x,max (-e i l x) 0 ∂μ)≤(∫ x,C0*Real.exp (θ*H i l x)+C0 ∂μ) at hi
  rw [integral_add h1 h2,integral_const_mul,integral_const] at hi
  exact hi.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hExp i l) hC0) _)

include hk hρ hρ' hu hBase ha hb hkappa he hke hkn htrace hθ hC0 hExpInt hExp hUpper hLow hRec in
theorem originalU05EnergyUniformFull851 (ε:ℝ) (hε:0<ε):
    ∀ᶠ i in (atTop:Filter ℕ),∀ l,∫ x,|e i l x| ∂μ<ε:=by
  let E:=originalU05EnergyNegSup851 μ e
  let U:=fun i=>sSup (range (u i))
  let g:=fun i l x=>max (-e i l x) 0
  have hg:∀ i l,Integrable (g i l) μ:=fun i l=>(he i l).neg.sup (integrable_zero A ℝ μ)
  have hgp:∀ i l,∀ᵐ x ∂μ,0≤g i l x:=fun i l=>Eventually.of_forall fun _=>le_max_right _ _
  have hEt:Tendsto E atTop (𝓝 0):=
    originalU05NegativeTail_sup_tendsto851 μ H g hg hgp hθ hC0 hExpInt hExp hUpper hLow
  have hUt:Tendsto U atTop (𝓝 0):=
    originalU05EnergyUniform_tendsto851 u E k hk hρ hρ' hu hBase hRec hEt
  have hT:Tendsto (fun i=>U i/(4*a)+(1+b/a)*E i) atTop (𝓝 0):=by
    simpa [zero_div,mul_zero,add_zero] using (hUt.div_const (4*a)).add (hEt.const_mul (1+b/a))
  filter_upwards [hT.eventually (eventually_lt_nhds hε)] with i hi
  intro l
  have hab:=originalU05Energy_abs_from_signed851 μ (e i l) (κ i l)
      ha (hkappa i l) (he i l) (hke i l) (hkn i l) (htrace i l)
  have hU:u i l≤U i:=le_csSup (originalU05EnergyUniform_finite851 u E k hk hρ hBase hRec i) ⟨l,rfl⟩
  have hE:(∫ x,g i l x ∂μ)≤E i:=
    le_csSup (originalU05EnergyNeg_finite851 μ e H he hθ hC0 hExpInt hExp hUpper i) ⟨l,rfl⟩
  exact (hab.trans (add_le_add (div_le_div_of_nonneg_right hU (by positivity))
    (mul_le_mul_of_nonneg_left hE (by positivity)))).trans_lt hi

#print axioms XuGap.NativeSchwartz.originalU05EnergyNeg_finite851
#print axioms XuGap.NativeSchwartz.originalU05EnergyUniformFull851
end XuGap.NativeSchwartz
