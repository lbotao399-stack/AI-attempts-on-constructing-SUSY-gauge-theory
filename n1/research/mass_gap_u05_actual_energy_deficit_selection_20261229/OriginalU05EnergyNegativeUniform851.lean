import XuGap.OriginalU05EnergyNegativeTail851

/-! Lemma7 is uniform over the original shifted cutoff index l.
The negative integral tending to zero is likewise uniform, not
merely pointwise in l. -/
noncomputable section
open MeasureTheory Filter Topology
namespace XuGap.NativeSchwartz
variable {A:Type} [MeasurableSpace A] (μ:Measure A) [IsFiniteMeasure μ]
 (H g:ℕ→ℕ→A→ℝ)
 (hG:∀ i l,Integrable (g i l) μ) (hNonneg:∀ i l,∀ᵐ x ∂μ,0≤g i l x)
 {θ C0 C1:ℝ} (hθ:0<θ) (hC0:0≤C0)
 (hExpInt:∀ i l,Integrable (fun x=>Real.exp (θ*H i l x)) μ)
 (hExp:∀ i l,∫ x,Real.exp (θ*H i l x) ∂μ≤C1)
 (hUpper:∀ i l,∀ᵐ x ∂μ,g i l x≤C0*Real.exp ((θ/2)*H i l x))
 (hLow:∀ K ε:ℝ,0<ε→∀ᶠ i in (atTop:Filter ℕ),∀ l,∀ᵐ x ∂μ,H i l x≤K→g i l x≤ε)

include hG hNonneg hθ hC0 hExpInt hExp hUpper hLow in
theorem originalU05NegativeTail_uniform851 (ε:ℝ) (hε:0<ε):
    ∀ᶠ i in (atTop:Filter ℕ),∀ l,∫ x,g i l x ∂μ<ε:=by
  by_contra! h
  have hf:∃ᶠ i in atTop,∃ l,ε≤∫ x,g i l x ∂μ:=by
    change ¬∀ᶠ i in atTop, ¬∃ l,ε≤∫ x,g i l x ∂μ
    simpa only [not_exists,not_le] using h
  obtain ⟨ns,hns,hbad⟩:=extraction_of_frequently_atTop hf
  choose l hl using hbad
  let H' n:=H (ns n) (l n)
  let g' n:=g (ns n) (l n)
  have hLow':∀ K η:ℝ,0<η→∀ᶠ n in (atTop:Filter ℕ),∀ᵐ x ∂μ,H' n x≤K→g' n x≤η:=by
    intro K η hη
    have h:∀ᶠ n in (atTop:Filter ℕ),∀ j,∀ᵐ x ∂μ,
      H (ns n) j x≤K→g (ns n) j x≤η:=hns.tendsto_atTop.eventually (hLow K η hη)
    filter_upwards [h] with n hn
    exact hn (l n)
  have ht:=originalU05NegativeTail_tendsto851 μ H' g'
    (fun n=>hG _ _) (fun n=>hNonneg _ _) hθ hC0
    (fun n=>hExpInt _ _) (fun n=>hExp _ _) (fun n=>hUpper _ _) hLow'
  obtain ⟨n,hn⟩:∃ n,(∫ x,g' n x ∂μ)<ε:=(ht.eventually (eventually_lt_nhds hε)).exists
  exact (not_lt_of_ge (hl n)) hn

include hG hNonneg hθ hC0 hExpInt hExp hUpper hLow in
theorem originalU05NegativeTail_sup_tendsto851:
    Tendsto (fun i=>sSup (Set.range fun l=>∫ x,g i l x ∂μ)) atTop (𝓝 0):=by
  have hB (i:ℕ):BddAbove (Set.range fun l=>∫ x,g i l x ∂μ):=by
    refine ⟨C0*C1+(μ Set.univ).toReal*C0,?_⟩
    intro y hy
    rcases hy with ⟨l,rfl⟩
    have hh:∀ᵐ x ∂μ,g i l x≤C0*Real.exp (θ*H i l x)+C0:=by
      filter_upwards [hUpper i l] with x hx
      by_cases h:0≤H i l x
      · have hm:Real.exp (θ/2*H i l x)≤Real.exp (θ*H i l x):=
          Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hθ.le h])
        exact (hx.trans (mul_le_mul_of_nonneg_left hm hC0)).trans (le_add_of_nonneg_right hC0)
      · -- Original deficits are nonnegative; to avoid an unnecessary
        -- positivity premise, use the constant C0 instead of 1.
        have hm:Real.exp (θ/2*H i l x)≤1:=by
          rw [←Real.exp_zero];apply Real.exp_le_exp.mpr
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hθ.le (le_of_not_ge h)]
        have hc:=hx.trans (mul_le_mul_of_nonneg_left hm hC0)
        exact (hc.trans_eq (mul_one _)).trans (le_add_of_nonneg_left (mul_nonneg hC0 (Real.exp_nonneg _)))
    have h1:Integrable (fun x=>C0*Real.exp (θ*H i l x)) μ:=(hExpInt i l).const_mul C0
    have h2:Integrable (fun _:A=>C0) μ:=integrable_const _
    have hi:=integral_mono_ae (hG i l) (h1.add h2) hh
    change (∫ x,g i l x ∂μ)≤(∫ x,C0*Real.exp (θ*H i l x)+C0 ∂μ) at hi
    rw [integral_add h1 h2,integral_const_mul,integral_const] at hi
    exact hi.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hExp i l) hC0) _)
  have hn (i:ℕ):0≤sSup (Set.range fun l=>∫ x,g i l x ∂μ):=
    (integral_nonneg_of_ae (hNonneg i 0)).trans (le_csSup (hB i) ⟨0,rfl⟩)
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [originalU05NegativeTail_uniform851 μ H g hG hNonneg hθ hC0 hExpInt hExp hUpper hLow (ε/2) (half_pos he)] with n hn'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hn n)]
  exact (csSup_le (Set.range_nonempty _) (by rintro y ⟨l,rfl⟩;exact (hn' l).le)).trans_lt (half_lt_self he)

#print axioms XuGap.NativeSchwartz.originalU05NegativeTail_uniform851
#print axioms XuGap.NativeSchwartz.originalU05NegativeTail_sup_tendsto851
end XuGap.NativeSchwartz
