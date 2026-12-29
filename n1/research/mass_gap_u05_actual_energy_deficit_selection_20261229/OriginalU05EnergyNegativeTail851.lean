import XuGap.OriginalU05EnergyMean851
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Use the original exponential deficit moment directly, rather than
 an independently supplied L² tail. Original Lemma6(b) at η=θ/2 and
 Lemma7 give convergence of the actual negative part. -/
noncomputable section
open MeasureTheory Filter Topology
namespace XuGap.NativeSchwartz
variable {A:Type} [MeasurableSpace A] (μ:Measure A) [IsFiniteMeasure μ]
 (H g:ℕ→A→ℝ)
 (hG:∀ n,Integrable (g n) μ) (hNonneg:∀ n,∀ᵐ x ∂μ,0≤g n x)
 {θ C0 C1:ℝ} (hθ:0<θ) (hC0:0≤C0) (hC1:0≤C1)
 (hExpInt:∀ n,Integrable (fun x=>Real.exp (θ*H n x)) μ)
 (hExp:∀ n,∫ x,Real.exp (θ*H n x) ∂μ≤C1)
 (hUpper:∀ n,∀ᵐ x ∂μ,g n x≤C0*Real.exp ((θ/2)*H n x))
 (hLow:∀ K ε:ℝ,0<ε→∀ᶠ n in (atTop:Filter ℕ),∀ᵐ x ∂μ,H n x≤K→g n x≤ε)

include hG hExpInt hExp hUpper hLow hθ hC0 in
theorem originalU05NegativeTail_bound851 (K ε:ℝ) (hε:0<ε):
    ∀ᶠ n in (atTop:Filter ℕ),∫ x,g n x ∂μ≤
      (μ Set.univ).toReal*ε+C0*Real.exp (-(θ/2)*K)*C1:=by
  filter_upwards [hLow K ε hε] with n hn
  let c:=C0*Real.exp (-(θ/2)*K)
  have hc:0≤c:=mul_nonneg hC0 (Real.exp_nonneg _)
  have hh:∀ᵐ x ∂μ,g n x≤ε+c*Real.exp (θ*H n x):=by
    filter_upwards [hn,hUpper n] with x hx hy
    by_cases hK:H n x≤K
    · exact (hx hK).trans (le_add_of_nonneg_right (mul_nonneg hc (Real.exp_nonneg _)))
    · have hE: (θ/2)*H n x≤-(θ/2)*K+θ*H n x:=by
        nlinarith [mul_nonneg (show 0≤θ/2 by positivity) (sub_nonneg.mpr (le_of_not_ge hK))]
      have hE': Real.exp ((θ/2)*H n x)≤Real.exp (-(θ/2)*K)*Real.exp (θ*H n x):=by
        rw [←Real.exp_add]
        exact Real.exp_le_exp.mpr hE
      exact (hy.trans ((mul_le_mul_of_nonneg_left hE' hC0).trans_eq (by unfold c;ring))).trans
        (le_add_of_nonneg_left hε.le)
  have Hconst:Integrable (fun _:A=>ε) μ:=integrable_const _
  have Htail:= (hExpInt n).const_mul c
  have hi:=integral_mono_ae (hG n) (Hconst.add Htail) hh
  change (∫ x,g n x ∂μ)≤∫ x,ε+c*Real.exp (θ*H n x) ∂μ at hi
  rw [integral_add Hconst Htail,integral_const,integral_const_mul] at hi
  change (∫ x,g n x ∂μ)≤(μ Set.univ).toReal*ε+c*(∫ x,Real.exp (θ*H n x) ∂μ) at hi
  exact hi.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hExp n) hc) _)

include hG hNonneg hExpInt hExp hUpper hLow hθ hC0 in
theorem originalU05NegativeTail_tendsto851:
    Tendsto (fun n=>∫ x,g n x ∂μ) atTop (𝓝 0):=by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let V:ℝ:=(μ Set.univ).toReal
  let η:=ε/(4*(1+V))
  have hV:0≤V:=ENNReal.toReal_nonneg
  have hη:0<η:=by unfold η;positivity
  have hVη: V*η≤ε/4:=by
    unfold η
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (show 0<4*(1+V) by positivity)).2
    nlinarith
  have he:Tendsto (fun K:ℝ=>Real.exp (-(θ/2)*K)) atTop (𝓝 0):=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by linarith :-(θ/2)<0)).2 tendsto_id)
  have he':Tendsto (fun K:ℝ=>C0*Real.exp (-(θ/2)*K)*C1) atTop (𝓝 0):=by
    simpa using (he.const_mul C0).mul_const C1
  obtain ⟨K,hK⟩:∃ K:ℝ,C0*Real.exp (-(θ/2)*K)*C1<ε/4:=
    (he'.eventually (eventually_lt_nhds (by positivity :0<ε/4))).exists
  filter_upwards [originalU05NegativeTail_bound851 μ H g hG hθ hC0 hExpInt hExp hUpper hLow K η hη] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg_of_ae (hNonneg n))]
  linarith

#print axioms XuGap.NativeSchwartz.originalU05NegativeTail_bound851
#print axioms XuGap.NativeSchwartz.originalU05NegativeTail_tendsto851
end XuGap.NativeSchwartz
