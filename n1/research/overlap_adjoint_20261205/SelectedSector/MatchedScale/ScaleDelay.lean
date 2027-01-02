import XuGap.ActualU03SuperlogDelay948
import XuGap.ActualU03BudgetAssembly948

/-! Occupied trajectory (5). The number of extra levels is fixed
before the delay. There is one delay for every later level and period. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualU03RadiusBudget948 ActualU03SuperlogDelay948

theorem radius_atTop : Tendsto radius atTop atTop := by
  have hz : Tendsto Z atTop atTop :=
    tendsto_atTop_add_const_left _ _ Real.tendsto_log_atTop
  have h := ((Real.tendsto_exp_div_pow_atTop 30).comp hz).const_mul_atTop
    (inv_pos.mpr (Real.exp_pos 1))
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply,radius,Z,Real.exp_add,Real.exp_log hx,
    ← mul_div_assoc,inv_mul_cancel_left₀ (Real.exp_pos 1).ne']

theorem correction_atTop (C : ℝ) :
    Tendsto (correction C) atTop (𝓝 0) := by
  have h : Tendsto scaleS atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))
  exact tendsto_const_nhds.div_atTop h

theorem correction_late {ell C : ℝ} (he : 0 < ell) (hc : 0 ≤ C) :
    ∀ᶠ v : ℝ in atTop, 400 * correction C v * (Z (v+ell))^32 ≤ ell := by
  have h := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have h₂ := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp h
  have h₃ := (Real.tendsto_exp_atTop.comp (h₂.atTop_mul_const
    (by norm_num : (0:ℝ) < 2⁻¹))).const_mul_atTop he
  filter_upwards [eventually_ge_atTop ell,Real.tendsto_log_atTop.eventually_ge_atTop 2,
    h.eventually_ge_atTop 66,h₃.eventually_ge_atTop (400*C)] with v hv hl hz hb
  apply explicit_delay v ell C (he.trans_le hv) he hc hv hl hz
  simpa only [Function.comp_apply,div_eq_mul_inv] using hb

variable {x ell C : ℝ} {K : ℕ}

structure Delayed (x ell C : ℝ) (K : ℕ) : Prop where
  pos : 0 < x
  step : 0 < ell
  price : 0 ≤ C
  start : 60 ≤ Z x
  shift : K*ell ≤ x
  budget : ∀ v ≥ x, 400 * correction C v * (Z (v+ell))^32 ≤ ell
  small : ∀ v ≥ x, correction C v ≤ (K:ℝ)⁻¹

theorem all_late (he : 0 < ell) (hc : 0 ≤ C) (hk : 0 < K) :
    ∀ᶠ x in atTop, Delayed x ell C K := by
  have hs := (correction_atTop C).eventually (gt_mem_nhds
    (show (0:ℝ) < (K:ℝ)⁻¹ by positivity))
  obtain ⟨b,hb⟩ := eventually_atTop.1 ((correction_late he hc).and hs)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (K*ell),
    eventually_ge_atTop b,Real.tendsto_log_atTop.eventually_ge_atTop 59] with x hx ht hm hz
  exact ⟨hx,he,hc,by unfold Z; linarith only [hz],ht,
    fun v hv => (hb v (hm.trans hv)).1,fun v hv => (hb v (hm.trans hv)).2.le⟩

#print axioms XuGap.SelectedSector.radius_atTop
#print axioms XuGap.SelectedSector.correction_atTop
#print axioms XuGap.SelectedSector.correction_late
#print axioms XuGap.SelectedSector.Delayed
#print axioms XuGap.SelectedSector.all_late
end XuGap.SelectedSector
