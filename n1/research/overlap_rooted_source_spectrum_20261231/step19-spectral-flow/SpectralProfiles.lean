import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Scalar profiles for the actual bounded-resolvent calculus. Values at
spectral zero are explicit continuous extensions, never an assumed gap. -/
set_option autoImplicit false
noncomputable section
open scoped Topology Interval
open Filter Set MeasureTheory
namespace Step19Prep.Spectral

def resolventProfile (r : ℝ) : ℝ :=
  if 0<r then (1-Real.log r)⁻¹ else 0

def edgeProfile (r : ℝ) : ℝ := 1-Real.exp (-1)*r

def heatProfile (t r : ℝ) : ℝ :=
  if 0<r then Real.exp (t*(1-r⁻¹)) else 0

theorem resolventProfile_zero : resolventProfile 0=0 := by simp [resolventProfile]

theorem resolventProfile_mem {r : ℝ} (hr : r∈Icc 0 1) : resolventProfile r∈Icc 0 1 := by
  rcases eq_or_lt_of_le hr.1 with h|h
  · simp [←h,resolventProfile]
  · have hl := Real.log_nonpos h.le hr.2
    rw [resolventProfile,if_pos h]
    exact ⟨inv_nonneg.mpr (by linarith),inv_le_one_of_one_le₀ (by linarith)⟩

theorem resolventProfile_continuous : ContinuousOn resolventProfile (Icc 0 1) := by
  intro r hr
  rcases eq_or_lt_of_le hr.1 with h|h
  · subst r
    rw [←continuousWithinAt_sdiff_self,ContinuousWithinAt,resolventProfile_zero]
    have hh : Tendsto (fun x:ℝ=>(1-Real.log x)⁻¹) (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_inv_atTop_zero.comp
      have ht := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
      simpa only [Function.comp_def,sub_eq_add_neg] using (tendsto_atTop_add_const_left _ (1:ℝ) ht)
    have hs : Icc (0:ℝ) 1 \ {0} ⊆ Ioi 0 := by
      rintro x ⟨hx,hne⟩
      exact lt_of_le_of_ne hx.1 (Ne.symm hne)
    apply (hh.mono_left (nhdsWithin_mono _ hs)).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (if_pos (hs hx)).symm
  · have hd : 1-Real.log r≠0 := by
      have := Real.log_nonpos h.le hr.2
      linarith
    have hc : ContinuousAt (fun x : ℝ => (1-Real.log x)⁻¹) r :=
      (continuousAt_const.sub (Real.continuousAt_log h.ne')).inv₀ hd
    apply hc.continuousWithinAt.congr_of_eventuallyEq
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with x hx
      exact if_pos hx
    · exact if_pos h

theorem heatProfile_continuous {t : ℝ} (ht : 0<t) :
    ContinuousOn (heatProfile t) (Icc 0 1) := by
  intro r hr
  rcases eq_or_lt_of_le hr.1 with h|h
  · subst r
    have hz : heatProfile t 0=0 := by simp [heatProfile]
    rw [←continuousWithinAt_sdiff_self,ContinuousWithinAt,hz]
    have hi : Tendsto (fun x:ℝ=>x⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have hb : Tendsto (fun x:ℝ=>t*(1-x⁻¹)) (𝓝[>] 0) atBot := by
      have hn := tendsto_neg_atTop_atBot.comp hi
      have hh := tendsto_atBot_add_const_left _ (1:ℝ) hn
      simpa only [Function.comp_def,sub_eq_add_neg] using hh.const_mul_atBot ht
    have hc := Real.tendsto_exp_atBot.comp hb
    have hs : Icc (0:ℝ) 1 \ {0} ⊆ Ioi 0 := by
      rintro x ⟨hx,hne⟩
      exact lt_of_le_of_ne hx.1 (Ne.symm hne)
    apply (hc.mono_left (nhdsWithin_mono _ hs)).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (if_pos (hs hx)).symm
  · have hc : ContinuousAt (fun x : ℝ=>Real.exp (t*(1-x⁻¹))) r :=
      (continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.inv₀ h.ne'))).rexp
    apply hc.continuousWithinAt.congr_of_eventuallyEq
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with x hx
      exact if_pos hx
    · exact if_pos h

theorem heat_resolventProfile {t r : ℝ} (ht : 0<t) (hr : r∈Icc 0 1) :
    heatProfile t (resolventProfile r)=r^t := by
  rcases eq_or_lt_of_le hr.1 with h|h
  · simp [←h,resolventProfile,heatProfile,Real.zero_rpow ht.ne']
  · have hd : 0<1-Real.log r := by have := Real.log_nonpos h.le hr.2; linarith
    rw [resolventProfile,if_pos h,heatProfile,if_pos (inv_pos.mpr hd),inv_inv,
      Real.rpow_def_of_pos h]
    congr 1
    ring

theorem scalar_average {r : ℝ} (hr : r∈Icc 0 1) :
    (∫ t in Ioc (0:ℝ) 1,Real.exp (-t)*r^t)=
      resolventProfile r * edgeProfile r := by
  rcases eq_or_lt_of_le hr.1 with h|h
  · rw [←h,resolventProfile_zero,zero_mul]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    simp [Real.zero_rpow ht.1.ne']
  · have hd : Real.log r-1≠0 := by
      have := Real.log_nonpos h.le hr.2
      linarith
    have he : (fun t:ℝ=>Real.exp (-t)*r^t) =
        (fun t=>Real.exp ((Real.log r-1)*t)) := by
      funext t
      rw [Real.rpow_def_of_pos h,←Real.exp_add]
      congr 1
      ring
    rw [he,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    have hd' (t : ℝ) :
        HasDerivAt (fun t=>Real.exp ((Real.log r-1)*t)/(Real.log r-1))
          (Real.exp ((Real.log r-1)*t)) t := by
      have hl : HasDerivAt (fun t : ℝ=>(Real.log r-1)*t) (Real.log r-1) t := by
        simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul (Real.log r-1)
      simpa only [div_eq_mul_inv,mul_assoc,mul_inv_cancel₀ hd,mul_one] using
        hl.exp.div_const (Real.log r-1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=> hd' t)
      ((by fun_prop : Continuous (fun t:ℝ=>Real.exp ((Real.log r-1)*t))).intervalIntegrable _ _),resolventProfile,if_pos h,edgeProfile]
    simp only [mul_one,mul_zero,Real.exp_zero,Real.exp_sub,Real.exp_log h,div_eq_mul_inv]
    rw [Real.exp_neg]
    have hd2 : 1-Real.log r≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hd))
    field_simp [hd,hd2,Real.exp_ne_zero]; ring

end Step19Prep.Spectral
