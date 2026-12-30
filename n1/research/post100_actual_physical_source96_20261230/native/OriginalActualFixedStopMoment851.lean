import Mathlib
set_option linter.unusedSectionVars false
namespace XuGap.ActualFixedStopMoment851
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {Ω A:Type*} [MeasurableSpace Ω] [Fintype A]
variable (μ:Measure Ω) [IsProbabilityMeasure μ]
/-- Exact finite list of installed component grades on the actual positive
probe probability. Candidates are registered finite labels at the cutoff,
zero when absent. Nothing is conditioned on a future good event. -/
theorem actual_installed_moment_identity (Q T:Ω→ℝ)(d:A→Ω→ℝ)
    (hQT:Integrable (fun x=>Q x*T x) μ)
    (hd:∀ a,Integrable (fun x=>Q x*d a x) μ)
    (hLedger:∀ᵐ x ∂μ,Q x=T x+(∑ a,d a x)/2):
    (∫ x,Q x^2 ∂μ)=(∫ x,Q x*T x ∂μ)+(∑ a,∫ x,Q x*d a x ∂μ)/2:=by
  have hE : Integrable (fun x => (∑ a,Q x*d a x)/2) μ :=
    (integrable_finsetSum _ (fun a _=>hd a)).div_const _
  calc
    _ = ∫ x,Q x*T x+(∑ a,Q x*d a x)/2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hLedger] with x hx
      rw [←Finset.mul_sum]
      have hh:=congrArg (fun v:ℝ=>Q x*v) hx
      nlinarith only [hh]
    _ = _ := by
      rw [integral_add hQT hE,integral_div,integral_finsetSum]
      exact fun a _=>hd a
theorem actual_terminal_young (Q T:Ω→ℝ)(B:ℝ)
    (_hB:0≤B)(hT:∀ᵐ x ∂μ,|T x|≤B)
    (hQ:Integrable (fun x=>Q x^2) μ)
    (hQT:Integrable (fun x=>Q x*T x) μ):
    (∫ x,Q x*T x ∂μ)≤(∫ x,Q x^2 ∂μ)/4+B^2:=by
  have hpoint : ∀ᵐ x ∂μ,Q x*T x≤Q x^2/4+B^2:=by
    filter_upwards [hT] with x hx
    have hh: T x^2≤B^2:=by
      have hh' := pow_le_pow_left₀ (abs_nonneg (T x)) hx 2
      rwa [sq_abs] at hh'
    nlinarith [sq_nonneg (Q x/2-T x)]
  have hI := (hQ.div_const 4).add (integrable_const (B^2))
  calc
    _ ≤ ∫ x,Q x^2/4+B^2 ∂μ := integral_mono_ae hQT hI hpoint
    _ = _ := by rw [integral_add (hQ.div_const 4) (integrable_const _),integral_div,integral_const];simp
/-- All actual high/low/overflow signed grades are summed before final
absorption. The hypothesis is the compensated same-law marked source;
no separate positive-law denominator. -/
theorem actual_fixed_stop_moment_bound (Q T:Ω→ℝ)(d:A→Ω→ℝ)(B C η:ℝ)
    (hB:0≤B)(hη:0≤η ∧ η≤1/2)
    (hT:∀ᵐ x ∂μ,|T x|≤B)
    (hQ:Integrable (fun x=>Q x^2) μ)
    (hQT:Integrable (fun x=>Q x*T x) μ)
    (hd:∀ a,Integrable (fun x=>Q x*d a x) μ)
    (hLedger:∀ᵐ x ∂μ,Q x=T x+(∑ a,d a x)/2)
    (hPressure:(∑ a,∫ x,Q x*d a x ∂μ)/2 ≤ C+η*((∫ x,Q x^2 ∂μ)+1)):
    (∫ x,Q x^2 ∂μ)≤4*(B^2+C+η):=by
  have hid:=actual_installed_moment_identity μ Q T d hQT hd hLedger
  have hterm:=actual_terminal_young μ Q T B hB hT hQ hQT
  have hnon:0≤∫ x,Q x^2 ∂μ:=integral_nonneg (fun x=>sq_nonneg _)
  have hm:=mul_le_mul_of_nonneg_right hη.2 hnon
  nlinarith only [hid,hterm,hPressure,hm]
/-- One fixed physical positive probe and its bounded-index window.
A uniform second-moment cap gives a genuine ≥1/2 atom-list event. -/
theorem actual_fixed_index_window (Q:Ω→ℝ)(C K:ℝ)
    (hQm:Measurable Q)(hQ:Integrable (fun x=>Q x^2) μ)
    (hU:(∫ x,Q x^2 ∂μ)≤C)(hK:0<K)(hC:2*C≤K^2):
    (1/2:ℝ)≤μ.real {x | |Q x|<K}:=by
  let S:Set Ω:={x|K^2≤Q x^2}
  have hS : MeasurableSet S:=measurableSet_le measurable_const (hQm.pow_const 2)
  have hm:K^2*μ.real S≤∫ x,Q x^2 ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun x=>sq_nonneg (Q x)) hQ (K^2)
  have hhalf:μ.real S≤1/2:=by
    have hpos : 0<K^2:=sq_pos_of_pos hK
    by_contra hn
    have hlt:=mul_lt_mul_of_pos_left (lt_of_not_ge hn) hpos
    linarith only [hm,hU,hC,hlt]
  have hcomp:μ.real S+μ.real Sᶜ=1:=by
    simpa using measureReal_add_measureReal_compl (μ:=μ) hS
  have hsub:Sᶜ⊆{x| |Q x|<K}:=by
    intro x hx
    change ¬ K^2≤Q x^2 at hx
    change |Q x|<K
    by_contra hh
    have hle:K≤|Q x|:=le_of_not_gt hh
    have hp:=pow_le_pow_left₀ hK.le hle 2
    rw [sq_abs] at hp
    exact hx hp
  have hb:=measureReal_mono (μ:=μ) hsub
  linarith
/-- Actual Q⁴-weighted exceptional-event receiver. The same physical probe
measure is used inside and outside the genuine event, with no conditioning. -/
theorem actual_rare_Q2_bound (Q:Ω→ℝ)(s:Set Ω)(hS:MeasurableSet s)
    (hQm:Measurable Q)(hQ4:Integrable (fun x=>Q x^4) μ):
    (∫ x in s,Q x^2 ∂μ)≤Real.sqrt (∫ x,Q x^4 ∂μ)*Real.sqrt (μ.real s):=by
  let f : Ω→ℝ := fun x=>Q x^2
  let g : Ω→ℝ := s.indicator (fun _=>1)
  have hf : MemLp f 2 μ := by
    apply (memLp_two_iff_integrable_sq (hQm.pow_const 2).aestronglyMeasurable).2
    convert hQ4 using 2
    ring
  have hg : MemLp g 2 μ := memLp_indicator_const 2 hS 1 (Or.inr (by finiteness))
  have hf' : MemLp f (ENNReal.ofReal 2) μ:=by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal 2) μ:=by simpa using hg
  have hh:=integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
  have hfg:(fun x=>‖f x‖*‖g x‖)=s.indicator f:=by
    funext x
    by_cases hx:x∈s <;> simp [f,g,hx]
  have hf4:(fun x=>‖f x‖^(2:ℝ))=(fun x=>Q x^4):=by
    funext x
    rw [Real.rpow_two]
    simp [f]
    ring
  have hg2:(fun x=>‖g x‖^(2:ℝ))=g:=by
    funext x
    by_cases hx:x∈s <;> simp [g,hx]
  rw [hfg,hf4,hg2,integral_indicator hS] at hh
  unfold g at hh
  rw [integral_indicator hS] at hh
  simp only [integral_const,smul_eq_mul,mul_one,Real.sqrt_eq_rpow] at hh ⊢
  simpa [f,measureReal_def] using hh
/-- Bare charge is an actual integer (indeed even in the target theory), so
the rank-weighted rare event needs Q², not a new |Q| moment. -/
theorem abs_integer_le_sq (z:ℤ):|(z:ℝ)|≤(z:ℝ)^2:=by
  by_cases hz:z=0
  · simp [hz]
  · have hi : 1≤|z|:=by
      have hp:=abs_pos.mpr hz
      omega
    have hr: (1:ℝ)≤|(z:ℝ)|:=by exact_mod_cast hi
    have h:=mul_le_mul_of_nonneg_right hr (abs_nonneg (z:ℝ))
    rwa [one_mul,←pow_two,sq_abs] at h
/-- Q4 relative cumulants pay the same-probe rank-weighted exceptional term,
without multiplying a whole-volume bad-history probability. -/
theorem actual_rare_rank_weight (Q d:Ω→ℝ)(s:Set Ω)(hS:MeasurableSet s)
    (D C U:ℝ)(hD:0≤D)(hC:0≤C)(hU:0≤U)
    (hQm:Measurable Q)(hQ4:Integrable (fun x=>Q x^4) μ)
    (hInt:Integrable (fun x=>|Q x*d x|) (μ.restrict s))
    (hInteger:∀ᵐ x ∂μ,∃ z:ℤ,Q x=z)
    (hRank:∀ᵐ x ∂μ.restrict s,|d x|≤D)
    (hQ4rel:(∫ x,Q x^4 ∂μ)≤C*(U+1)^2):
    (∫ x in s,|Q x*d x| ∂μ)≤D*Real.sqrt C*(U+1)*Real.sqrt (μ.real s):=by
  have hQi:∀ᵐ x ∂μ.restrict s,∃ z:ℤ,Q x=z:=ae_mono μ.restrict_le_self hInteger
  have hp:∀ᵐ x ∂μ.restrict s,|Q x*d x|≤D*Q x^2:=by
    filter_upwards [hQi,hRank] with x hxi hxd
    obtain ⟨z,hz⟩:=hxi
    rw [abs_mul,hz]
    exact (mul_le_mul (abs_integer_le_sq z) hxd (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have hQ2 : Integrable (fun x=>Q x^2) μ :=
    (memLp_two_iff_integrable_sq (hQm.pow_const 2).aestronglyMeasurable).2
      (by convert hQ4 using 2 <;> ring) |>.integrable (by norm_num)
  have hi:=integral_mono_ae hInt ((hQ2.mono_measure μ.restrict_le_self).const_mul D) hp
  rw [integral_const_mul] at hi
  have hr:=actual_rare_Q2_bound μ Q s hS hQm hQ4
  have hs:=Real.sqrt_le_sqrt hQ4rel
  rw [Real.sqrt_mul hC,Real.sqrt_sq (by linarith : 0≤U+1)] at hs
  calc
    _≤D*(∫ x in s,Q x^2 ∂μ):=hi
    _≤D*(Real.sqrt (∫ x,Q x^4 ∂μ)*Real.sqrt (μ.real s)):=mul_le_mul_of_nonneg_left hr hD
    _≤D*(Real.sqrt C*(U+1)*Real.sqrt (μ.real s)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)) hD
    _=_:=by ring

end
end XuGap.ActualFixedStopMoment851
#print axioms XuGap.ActualFixedStopMoment851.abs_integer_le_sq
#print axioms XuGap.ActualFixedStopMoment851.actual_rare_rank_weight
#print axioms XuGap.ActualFixedStopMoment851.actual_rare_Q2_bound
#print axioms XuGap.ActualFixedStopMoment851.actual_fixed_index_window
#print axioms XuGap.ActualFixedStopMoment851.actual_installed_moment_identity
#print axioms XuGap.ActualFixedStopMoment851.actual_terminal_young
#print axioms XuGap.ActualFixedStopMoment851.actual_fixed_stop_moment_bound
