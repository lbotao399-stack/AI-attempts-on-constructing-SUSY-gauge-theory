import ActualOldNativeAffectedScaleAbsorption432
import ActualOldNativeMacroScaleLimit432
/-! Fixed L,J literal patch, exact original t upper log-square scale
and aF≤t. The actual weak-site guard is eventually met for any
positive δF, with no dependence on physical volume. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Filter Topology
theorem actualOldNativeOriginalFineScaleZero432(t:ℝ→ℝ)(Ct:ℝ)(hCt:0≤Ct)
    (ht:∀ᶠ x in 𝓝[>] (0:ℝ),0≤t x∧t x≤Ct*x*Real.exp ((Real.log (Real.log (x^(-2:ℝ))))^2)):
    Tendsto t (𝓝[>] 0) (𝓝 0):=by
  have hc:=actualOldNativeAffectedScaleAbsorption432 (fun _=>0) t (fun _=>0) 0 Ct (1/24)
    (by norm_num) hCt (by norm_num)
    (Filter.Eventually.of_forall (fun _=>by simp)) ht (Filter.Eventually.of_forall (fun _=>by simp))
  have hdiv:Tendsto (fun x:ℝ=>t x/x^((49:ℝ)/50)) (𝓝[>] 0) (𝓝 0):=by
    simpa using hc
  have hp:Tendsto (fun x:ℝ=>x^((49:ℝ)/50)) (𝓝[>] 0) (𝓝 0):=by
    have hc:=Real.continuousAt_rpow_const (0:ℝ) ((49:ℝ)/50) (Or.inr (by norm_num))
    have he:((0:ℝ)^((49:ℝ)/50))=0:=Real.zero_rpow (by norm_num)
    have ht':=hc.tendsto
    rw [he] at ht'
    exact ht'.mono_left nhdsWithin_le_nhds
  have hm:=hdiv.mul hp
  apply (by simpa using hm : Tendsto (fun x:ℝ=>(t x/x^((49:ℝ)/50))*x^((49:ℝ)/50)) (𝓝[>] 0) (𝓝 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx _).ne'
theorem actualOldNativeLocalLikelihoodScale432(t aF r:ℝ→ℝ)(Ct δF:ℝ)(p K:ℕ)
    (hCt:0≤Ct)(hδ:0<δF)
    (ht:∀ᶠ x in 𝓝[>] (0:ℝ),0≤t x∧t x≤Ct*x*Real.exp ((Real.log (Real.log (x^(-2:ℝ))))^2))
    (ha:∀ᶠ x in 𝓝[>] (0:ℝ),0≤aF x∧aF x≤t x)
    (hr:Tendsto r (𝓝[>] 0) atTop):
    ∀ᶠ x in 𝓝[>] (0:ℝ),1≤r x∧((K+2:ℕ):ℝ)≤r x∧96*(p:ℝ)^10*(2*aF x)<δF:=by
  have ht0:=actualOldNativeOriginalFineScaleZero432 t Ct hCt ht
  have ha0:Tendsto aF (𝓝[>] 0) (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0 (ha.mono fun _ h=>h.1) (ha.mono fun _ h=>h.2)
  have hh:Tendsto (fun x=>96*(p:ℝ)^10*(2*aF x)) (𝓝[>] 0) (𝓝 0):=by
    simpa using (ha0.const_mul (2:ℝ)).const_mul (96*(p:ℝ)^10)
  filter_upwards [hr.eventually_ge_atTop 1,hr.eventually_ge_atTop ((K+2:ℕ):ℝ),hh.eventually (gt_mem_nhds hδ)] with x h1 hk hs
  exact ⟨h1,hk,hs⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalFineScaleZero432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLocalLikelihoodScale432
