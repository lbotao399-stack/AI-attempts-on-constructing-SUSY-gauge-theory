import ChargeLimit.ConeMargin
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth spectral cutoffs. Their transition region is separated
from the joint cone. A linear damping estimate holds on the entire
closed support, locally uniformly in the imaginary displacement. -/
noncomputable section
open Paper Real Filter Set
open scoped InnerProductSpace Topology ContDiff
namespace ChargeLimit.Tubes
open Ordered

theorem transition_growth : Function.HasTemperateGrowth smoothTransition := by
  have hc : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  refine ⟨hc,fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    refine ⟨0,1,fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_nonneg (smoothTransition.nonneg x),
      pow_zero,mul_one]
    exact smoothTransition.le_one _
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    (hc.continuous_iteratedFDeriv (m:=n) (by exact_mod_cast le_top)).continuousOn
  refine ⟨0,max M 0,fun x => ?_⟩
  rw [pow_zero,mul_one]
  by_cases h : x ∈ Icc (0:ℝ) 1
  · exact (hM _ h).trans (le_max_left _ _)
  have hq : ∃ a : ℝ, smoothTransition =ᶠ[𝓝 x] fun _ => a := by
    rw [mem_Icc,not_and_or,not_le,not_le] at h
    rcases h with h|h
    · exact ⟨0,(gt_mem_nhds h).mono fun _ hx => smoothTransition.zero_of_nonpos hx.le⟩
    · exact ⟨1,(lt_mem_nhds h).mono fun _ hx => smoothTransition.one_of_one_le hx.le⟩
  obtain ⟨a,ha⟩ := hq
  rw [(ha.iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_const_of_ne hn]
  simp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {y : V} {δ : ℝ}

def ramp (y : V) (δ : ℝ) (x : V) : ℝ :=
  2 + δ + ⟪y,x⟫_ℝ - δ * √(1+‖x‖^2)

lemma ramp_growth (y : V) (δ : ℝ) : Function.HasTemperateGrowth (ramp y δ) := by
  unfold ramp
  simp_rw [Real.sqrt_eq_rpow]
  exact ((Function.HasTemperateGrowth.const _).add (innerSL ℝ y).hasTemperateGrowth).sub
    ((Function.HasTemperateGrowth.const _).mul
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow (V) (1/2)))

def cutoff (y : V) (δ : ℝ) (x : V) : ℂ :=
  (smoothTransition (ramp y δ x) : ℂ)

lemma cutoff_growth (y : V) (δ : ℝ) : Function.HasTemperateGrowth (cutoff y δ) :=
  Complex.ofRealCLM.hasTemperateGrowth.comp (transition_growth.comp (ramp_growth y δ))

lemma cutoff_near (hδ : 0 < δ) (ξ : V) (h : δ * ‖ξ‖ ≤ ⟪y,ξ⟫_ℝ) :
    ∀ᶠ x in 𝓝 ξ, cutoff y δ x = 1 := by
  have hr : 1 < ramp y δ ξ := by
    have hs : √(1+‖ξ‖^2) ≤ 1+‖ξ‖ := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [norm_nonneg ξ]⟩
    unfold ramp
    nlinarith [mul_le_mul_of_nonneg_left hs hδ.le,h]
  have hc := (ramp_growth y δ).1.continuous
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hr)] with x hx
  rw [cutoff,smoothTransition.one_of_one_le hx.le,Complex.ofReal_one]

lemma cutoff_support (hδ : 0 < δ) {x : V} (hx : x ∈ tsupport (cutoff y δ)) :
    δ * ‖x‖ ≤ 2 + δ + ⟪y,x⟫_ℝ := by
  have hr : 0 ≤ ramp y δ x := by
    refine closure_minimal (t:={u | 0 ≤ ramp y δ u}) ?_
      (isClosed_le continuous_const (ramp_growth y δ).1.continuous) hx
    intro u hu
    change 0 ≤ ramp y δ u
    by_contra! hn
    exact hu (by rw [cutoff,smoothTransition.zero_of_nonpos hn.le,Complex.ofReal_zero])
  exact (mul_le_mul_of_nonneg_left
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)) hδ.le).trans
      (sub_nonneg.mp hr)

theorem local_damping (hδ : 0 < δ) {x u : V} (hx : x ∈ tsupport (cutoff y δ))
    (hu : ‖u-y‖ < δ/2) :
    δ/2 * ‖x‖ - (2+δ) ≤ ⟪u,x⟫_ℝ := by
  have h := (abs_real_inner_le_norm (u-y) x).trans
    (mul_le_mul_of_nonneg_right hu.le (norm_nonneg _))
  rw [inner_sub_left] at h
  linarith [(abs_le.mp h).1,cutoff_support hδ hx]

lemma Margin.near_one {k : ℕ} {y : Bundle k} (h : Margin y δ) (hδ : 0 < δ)
    (ξ : Bundle k) (hξ : ξ ∈ jointCone k) :
    ∀ᶠ x in 𝓝 ξ, cutoff y δ x = 1 :=
  cutoff_near hδ ξ (h ξ hξ)

end ChargeLimit.Tubes
