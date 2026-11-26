-- SPDX-License-Identifier: Apache-2.0
import YM.RG.History

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG Filter
open scoped Topology

/-- The cost of the actual fitted block bounds the patch stage. -/
theorem fitted_stage_log_two {G : Gauge} {S : Calendar G} (h : S.Fits) (m : ℕ) :
    (S.J (m+1) : ℝ)^2 * Real.log 2 ≤ Real.log (S.schedule.block m).val := by
  let p := S.params (m+1)
  have hl : 0 < Real.log (S.schedule.block m).val := by
    apply Real.log_pos
    exact_mod_cast (show 1 < (S.schedule.block m).val from
      lt_of_lt_of_le (by norm_num) (S.schedule.block_large m))
  have hj : (0 : ℝ) < S.J (m+1) := by
    exact_mod_cast (show 0 < S.J (m+1) from lt_of_lt_of_le (by norm_num) (S.adm _))
  have hrel : 0 ≤ p.clip.relaxation := by
    by_contra! hneg
    have := mul_neg_of_neg_of_pos hneg p.width_pos
    linarith [p.slow_selector]
  have htwo : (2 : ℝ) ≤ 1 + p.paths + p.width⁻¹ + p.columns + p.clip.relaxation +
      p.supportExponent := by
    linarith [p.paths_pos, p.columns_ge, p.price_pos, inv_pos.mpr p.width_pos]
  have hcost := (div_le_iff₀ hl).mp (h.logCost m)
  have hlow := Real.log_le_log (by norm_num : (0 : ℝ) < 2) htwo
  change Real.log (1+p.paths+p.width⁻¹+p.columns+p.clip.relaxation+p.supportExponent) ≤
    ((S.J (m+1) : ℝ)^2)⁻¹ * Real.log (S.schedule.block m).val at hcost
  calc
    _ ≤ (S.J (m+1) : ℝ)^2 * (((S.J (m+1) : ℝ)^2)⁻¹ *
        Real.log (S.schedule.block m).val) :=
      mul_le_mul_of_nonneg_left (hlow.trans hcost) (sq_nonneg _)
    _ = _ := by field_simp

/-- Even the first fine-to-coarse factor eventually passes each fixed
    logarithmic size threshold as the mesh index tends to infinity. -/
theorem fitted_log_factor_tendsto {G : Gauge} {S : Calendar G} (h : S.Fits) :
    Tendsto (fun m => Real.log (S.schedule.block m).val) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_ge (a / Real.log 2)
  filter_upwards [h.deep.eventually_ge_atTop k] with m hm
  have hkj : (k : ℝ) ≤ S.J (m+1) := by exact_mod_cast hm.trans (h.mono (Nat.le_succ m))
  have hj : (1 : ℝ) ≤ S.J (m+1) := by
    exact_mod_cast (show 1 ≤ S.J (m+1) from le_trans (by norm_num) (S.adm _))
  have hlinear : a ≤ (S.J (m+1) : ℝ) * Real.log 2 :=
    (div_le_iff₀ htwo).mp (hk.trans hkj)
  exact hlinear.trans ((mul_le_mul_of_nonneg_right (by nlinarith : (S.J (m+1) : ℝ) ≤
    (S.J (m+1) : ℝ)^2) htwo.le).trans (fitted_stage_log_two h m))

#print axioms fitted_stage_log_two
#print axioms fitted_log_factor_tendsto
end OctoberRecovery
