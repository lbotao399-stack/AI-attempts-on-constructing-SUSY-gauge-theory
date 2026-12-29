import XuGap.OriginalU05DeficitAMGM851

/-! Integrating the actual Blaschke factor AM-GM bound retains a
 uniform moment independent of the number of zeros. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators
namespace XuGap.NativeSchwartz
variable {A:Type} [MeasurableSpace A] (μ:Measure A) [IsFiniteMeasure μ]
 {q:ℕ} [NeZero q] (a b:Fin q→A→ℝ) {α K:ℝ}
 (hα:0≤α) (hsmall:α*(q:ℝ)≤1/2)
 (ha:∀ᵐ x ∂μ,∀ i,0<a i x)
 (hb:∀ᵐ x ∂μ,∀ i,a i x≤b i x)
 (hm:∀ i,Measurable (fun x=>a i x^α))
 (hI:∀ i,Integrable (fun x=>b i x^((1:ℝ)/2)) μ)
 (hK:∀ i,∫ x,b i x^((1:ℝ)/2) ∂μ≤K)

include hα hsmall ha hb hm hI hK in
theorem originalU05Blaschke_moment851:
    Integrable (fun x=>∏ i:Fin q,a i x^α) μ ∧
      (∫ x,∏ i:Fin q,a i x^α ∂μ)≤(μ Set.univ).toReal+K:=by
  have hq:0<(q:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let g:=fun x=>1+(q:ℝ)⁻¹*(∑ i:Fin q,b i x^((1:ℝ)/2))
  have hg:Integrable g μ:= (integrable_const _).add
    ((integrable_finset_sum Finset.univ (fun i _=>hI i)).const_mul _)
  have hh:∀ᵐ x ∂μ,0≤∏ i:Fin q,a i x^α ∧ (∏ i:Fin q,a i x^α)≤g x:=by
    filter_upwards [ha,hb] with x hax hbx
    exact ⟨Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (hax i).le _),
      originalU05Blaschke_amgm851 (fun i=>a i x) (fun i=>b i x) hα hsmall hax hbx⟩
  have hm':Measurable (fun x=>∏ i:Fin q,a i x^α):=
    Finset.measurable_prod _ (fun i _=>hm i)
  have hi:Integrable (fun x=>∏ i:Fin q,a i x^α) μ:=
    hg.mono' hm'.aestronglyMeasurable (hh.mono fun x hx=>by rw [Real.norm_eq_abs,abs_of_nonneg hx.1];exact hx.2)
  refine ⟨hi,(integral_mono_ae hi hg (hh.mono fun _ hx=>hx.2)).trans ?_⟩
  unfold g
  rw [integral_add (integrable_const _) ((integrable_finset_sum Finset.univ (fun i _=>hI i)).const_mul _),
    integral_const,integral_const_mul,integral_finset_sum _ (fun i _=>hI i)]
  simp only [smul_eq_mul,mul_one]
  have hsum:∑ i:Fin q,∫ x,b i x^((1:ℝ)/2) ∂μ≤q*K:=
    (Finset.sum_le_sum (fun i _=>hK i)).trans_eq (by simp)
  apply add_le_add_left
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hq.le)).trans_eq
    (by rw [←mul_assoc,inv_mul_cancel₀ hq.ne',one_mul])
  
#print axioms XuGap.NativeSchwartz.originalU05Blaschke_moment851
end XuGap.NativeSchwartz
