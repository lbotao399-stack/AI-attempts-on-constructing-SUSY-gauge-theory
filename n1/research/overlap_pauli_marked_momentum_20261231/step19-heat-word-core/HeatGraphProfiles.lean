import ActualResolvent
import WeightedPhase
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! True bounded heat graph powers of the actual earlier resolvent R.
At zero spectral coordinate the energy-polynomial times heat tends to
zero; no artificially bounded energy spectrum is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology NNReal InnerProductSpace CStarAlgebra
open Filter Set Paper.CanonicalOS Step19Prep.Generator Step19Prep.Spectral
namespace Step19Prep.HeatCore

def powerProfile (s : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  if 0<r then (r⁻¹-1)^k * Real.exp (-s*(r⁻¹-1)) else 0

theorem powerProfile_continuous {s : ℝ} (hs : 0<s) (k : ℕ) :
    ContinuousOn (powerProfile s k) (Icc 0 1) := by
  intro r hr
  rcases eq_or_lt_of_le hr.1 with h|h
  · subst r
    have hz : powerProfile s k 0=0 := by simp [powerProfile]
    rw [←continuousWithinAt_sdiff_self,ContinuousWithinAt,hz]
    have hi : Tendsto (fun x:ℝ=>x⁻¹-1) (𝓝[>] 0) atTop := by
      simpa only [sub_eq_add_neg] using
        tendsto_atTop_add_const_right _ (-1:ℝ) tendsto_inv_nhdsGT_zero
    have he : Tendsto (fun x:ℝ=>x^k * Real.exp (-s*x)) atTop (𝓝 0) := by
      simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) s hs
    have hlim := he.comp hi
    have hb : Icc (0:ℝ) 1 \ {0} ⊆ Ioi 0 := by
      rintro x ⟨hx,hne⟩
      exact lt_of_le_of_ne hx.1 (Ne.symm hne)
    apply (hlim.mono_left (nhdsWithin_mono _ hb)).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (if_pos (hb hx)).symm
  · have hc : ContinuousAt (fun x:ℝ=>x⁻¹-1) r :=
      (continuousAt_id.inv₀ h.ne').sub continuousAt_const
    have hce : ContinuousAt (fun x:ℝ=> -s*(x⁻¹-1)) r := continuousAt_const.mul hc
    have hct := (hc.pow k).mul hce.rexp
    apply hct.continuousWithinAt.congr_of_eventuallyEq
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with x hx
      exact if_pos hx
    · exact if_pos h

/-- Scalar donor OriginalU05HeatGraphPower851, repinned to 4.32 Mathlib's
pow_div_factorial_le_exp. Bound has the same factorial and energy scale. -/
theorem scalar_heatPower_bound (E s : ℝ) (hE : 0≤E) (hs : 0<s) (k : ℕ) :
    E^k*Real.exp (-s*E)≤(k.factorial:ℝ)/s^k := by
  have h := Real.pow_div_factorial_le_exp (s*E) (mul_nonneg hs.le hE) k
  have hf : (0:ℝ)<k.factorial := by positivity
  have hp : 0<s^k := pow_pos hs _
  have h' := (div_le_iff₀ hf).mp h
  rw [mul_pow] at h'
  rw [neg_mul,Real.exp_neg,←div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hp).2
  simpa only [mul_comm] using h'

theorem powerProfile_bound {s r : ℝ} (hs : 0<s) (hr : r∈Icc 0 1) (k : ℕ) :
    ‖powerProfile s k r‖≤(k.factorial:ℝ)/s^k := by
  rcases eq_or_lt_of_le hr.1 with h|h
  · rw [←h,powerProfile,if_neg (by norm_num),norm_zero]
    positivity
  · have hE : 0≤r⁻¹-1 := sub_nonneg.mpr (one_le_inv₀ h |>.mpr hr.2)
    rw [powerProfile,if_pos h,Real.norm_of_nonneg (mul_nonneg (pow_nonneg hE _) (Real.exp_pos _).le)]
    exact scalar_heatPower_bound _ _ hE hs k

theorem powerProfile_zero_eq_heat (s r : ℝ) : powerProfile s 0 r=heatProfile s r := by
  by_cases h : 0<r
  · rw [powerProfile,heatProfile,if_pos h,if_pos h,pow_zero,one_mul]
    congr 1
    ring
  · simp [powerProfile,heatProfile,h]

/-- The r=0 branch is exact. For r>0, r*(λ+1)=1. -/
theorem powerProfile_recurrence (s r : ℝ) (k : ℕ) :
    r*(powerProfile s (k+1) r+powerProfile s k r)=powerProfile s k r := by
  by_cases hr : 0<r
  · simp only [powerProfile,if_pos hr,pow_succ]
    have hh : r*((r⁻¹-1)+1)=1 := by rw [sub_add_cancel,mul_inv_cancel₀ hr.ne']
    calc
      _ = (r*((r⁻¹-1)+1))*((r⁻¹-1)^k*Real.exp (-s*(r⁻¹-1))) := by ring
      _ = _ := by rw [hh,one_mul]
  · simp [powerProfile,hr]

variable {W V : Type} [AddCommGroup V] [TopologicalSpace V]
variable {K : W→W→ℂ} {S : YM.Kernel.Gram K} {P : TranslationInput W V K}
variable (F : TranslationFlow S P)

def heatPowerOp (s : ℝ) (k : ℕ) : S.H→L[ℂ] S.H :=
  cfc (powerProfile s k) (resolvent F)

theorem heatPower_zero (t : ℝ≥0) (ht : 0<t) :
    heatPowerOp F (t:ℝ) 0=F.E t := by
  rw [heatPowerOp,cfc_congr (fun r _=>powerProfile_zero_eq_heat t r),←heat_resolvent F t ht]

theorem heatPower_norm {s : ℝ} (hs : 0<s) (k : ℕ) :
    ‖heatPowerOp F s k‖≤(k.factorial:ℝ)/s^k := by
  unfold heatPowerOp
  exact norm_cfc_le (by positivity) (fun r hr=>powerProfile_bound hs (resolvent_spectrum F hr) k)

theorem heatPower_recurrence {s : ℝ} (hs : 0<s) (k : ℕ) :
    resolvent F*(heatPowerOp F s (k+1)+heatPowerOp F s k)=heatPowerOp F s k := by
  have h1 := (powerProfile_continuous hs (k+1)).mono (resolvent_spectrum F)
  have h0 := (powerProfile_continuous hs k).mono (resolvent_spectrum F)
  unfold heatPowerOp
  rw [←cfc_add _ _ _ h1 h0]
  calc
    _ = cfc (fun r:ℝ=>r*(powerProfile s (k+1) r+powerProfile s k r)) (resolvent F) := by
      rw [cfc_mul (fun r:ℝ=>r) (fun r:ℝ=>powerProfile s (k+1) r+powerProfile s k r)
        (resolvent F) continuousOn_id (h1.add h0),cfc_id' ℝ _ (resolvent_selfAdjoint F)]
    _ = _ := cfc_congr fun r _=>powerProfile_recurrence s r k

/-- Exact unbounded H graph step for all heat-power maps. -/
theorem heatPower_generator_step {s : ℝ} (hs : 0<s) (k : ℕ) (y : S.H) :
    ∃ x : (generator F).domain,(x:S.H)=heatPowerOp F s k y ∧
      generator F x=heatPowerOp F s (k+1) y := by
  have hh := congrArg (fun A : S.H→L[ℂ] S.H=>A y) (heatPower_recurrence F hs k)
  change resolvent F (heatPowerOp F s (k+1) y+heatPowerOp F s k y)=heatPowerOp F s k y at hh
  obtain ⟨x,hx,hxH⟩ := resolvent_right_inverse F
    (heatPowerOp F s (k+1) y+heatPowerOp F s k y)
  rw [hh] at hx
  rw [hx] at hxH
  exact ⟨x,hx,add_right_cancel hxH⟩

end Step19Prep.HeatCore
