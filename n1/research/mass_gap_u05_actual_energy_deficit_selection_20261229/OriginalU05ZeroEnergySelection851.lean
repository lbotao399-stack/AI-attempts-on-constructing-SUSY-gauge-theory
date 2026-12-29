import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Original Vacuum energy (23) and uniform deficit integrability
 imply one fixed original period subsequence, one coupling from a
 common conull set, then a coupling-dependent subsequence with bounded
 deficits. The ordering of selections is not interchangeable. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace XuGap.NativeSchwartz
variable {A:Type} [MeasurableSpace A] (μ:Measure A)
 (e:ℕ→A→ℝ) (d:ℕ→A→ℝ≥0∞)

theorem originalU05Energy_commonSubsequence851
    (he:∀ n,Integrable (e n) μ)
    (hL1:Tendsto (fun n=>∫ x,|e n x| ∂μ) atTop (𝓝 0)):
    ∃ ns:ℕ→ℕ,StrictMono ns∧∀ᵐ x ∂μ,Tendsto (fun n=>e (ns n) x) atTop (𝓝 0):=by
  have hlp:Tendsto (fun n=>eLpNorm (e n-(0:A→ℝ)) 1 μ) atTop (𝓝 0):=by
    simp only [sub_zero,eLpNorm_one_eq_lintegral_enorm]
    have h:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL1
    change Tendsto (fun n=>ENNReal.ofReal (∫ x,|e n x| ∂μ)) atTop (𝓝 (ENNReal.ofReal 0)) at h
    simp only [ENNReal.ofReal_zero] at h
    refine h.congr' (Eventually.of_forall fun n=>?_ )
    simpa only [Real.norm_eq_abs] using ofReal_integral_norm_eq_lintegral_enorm (he n)
  have hm:=tendstoInMeasure_of_tendsto_eLpNorm (p:=1) (by norm_num)
    (fun n=>(he n).aestronglyMeasurable) (aestronglyMeasurable_const (b:=0)) hlp
  simpa using hm.exists_seq_tendsto_ae

theorem originalU05Deficit_subsequence851
    (hd:∀ n,Measurable (d n)) {C:ℝ≥0∞} (hC:C≠∞)
    (hI:∀ n,∫⁻ x,d n x ∂μ≤C) (ns:ℕ→ℕ):
    ∀ᵐ x ∂μ,∃ b:ℕ,∃ k:ℕ→ℕ,StrictMono k∧∀ n,d (ns (k n)) x<b:=by
  let dd:=fun n=>d (ns n)
  have hm:∀ n,Measurable (dd n):=fun n=>hd (ns n)
  have hi:∫⁻ x,liminf (fun n=>dd n x) atTop ∂μ≤C:=by
    refine (lintegral_liminf_le hm).trans ?_
    rw [liminf_eq_iSup_iInf_of_nat]
    apply iSup_le
    intro n
    exact (iInf_le_of_le n (iInf_le_of_le le_rfl (hI (ns n))))
  have hfin:∀ᵐ x ∂μ,liminf (fun n=>dd n x) atTop<∞:=
    ae_lt_top (Measurable.liminf hm) (ne_top_of_le_ne_top hC hi)
  filter_upwards [hfin] with x hx
  obtain ⟨b,hb⟩:=ENNReal.exists_nat_gt hx.ne
  obtain ⟨k,hmono,hk⟩:=extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (h:=hb))
  exact ⟨b,k,hmono,hk⟩

theorem originalU05ZeroEnergy_boundedDeficit851
    (he:∀ n,Integrable (e n) μ)
    (hL1:Tendsto (fun n=>∫ x,|e n x| ∂μ) atTop (𝓝 0))
    (hd:∀ n,Measurable (d n)) {C:ℝ≥0∞} (hC:C≠∞)
    (hI:∀ n,∫⁻ x,d n x ∂μ≤C) (good:A→Prop)
    (hgood:∀ᵐ x ∂μ,good x):
    ∃ ns:ℕ→ℕ,StrictMono ns ∧ ∀ᵐ x ∂μ,
    good x ∧ ∃ b:ℕ,∃ k:ℕ→ℕ,StrictMono k ∧
      (∀ n,d (ns (k n)) x<b) ∧ Tendsto (fun n=>e (ns (k n)) x) atTop (𝓝 0):=by
  obtain ⟨ns,hns,hE⟩:=originalU05Energy_commonSubsequence851 μ e he hL1
  refine ⟨ns,hns,?_⟩
  filter_upwards [hE,originalU05Deficit_subsequence851 μ d hd hC hI ns,hgood] with x hx hD hg
  obtain ⟨b,k,hk,hbd⟩:=hD
  exact ⟨hg,b,k,hk,hbd,hx.comp hk.tendsto_atTop⟩

#print axioms XuGap.NativeSchwartz.originalU05Energy_commonSubsequence851
#print axioms XuGap.NativeSchwartz.originalU05Deficit_subsequence851
#print axioms XuGap.NativeSchwartz.originalU05ZeroEnergy_boundedDeficit851
end XuGap.NativeSchwartz
