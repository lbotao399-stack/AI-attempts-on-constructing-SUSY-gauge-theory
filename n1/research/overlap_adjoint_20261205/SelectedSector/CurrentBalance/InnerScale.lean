import SelectedSector.CurrentProfile

/-! The near part uses at most one power of u beyond the dimension-seven estimate. No test profile is changed at the insertion. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {P : CurrentProfile} {u C : ℝ} (W : CurrentWindow P u C)

theorem current_time_small (hu : 2 ≤ u) : 8*(u^4)⁻¹ ≤ 1/2 := by
  have p : 0 < u := by linarith
  have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) hu 4
  rw [← div_eq_mul_inv]
  exact (div_le_iff₀ (by positivity : 0 < u^4)).mpr (by linarith)

theorem CurrentWindow.inner_bound (hu : 2 ≤ u) (hc : 0 ≤ C)
    (t : ℝ) (ht : t ∈ Icc ((u^4)⁻¹) (8*(u^4)⁻¹)) :
    |W.full t - W.outside t + W.ward.flux| ≤ (C^2*spatialPrice + 8*C)/u := by
  have hp : 0 < u := by linarith
  have hh : 0 < (u^4)⁻¹ := by positivity
  have hr : 0 < u^5 := by positivity
  have w := W.ward.error W.side (hh.trans_le ht.1) (ht.2.trans (current_time_small hu))
  have h := spatial_error (ζ:=P.ζ) (g:=W.g 0 t) (C:=C*u) hh hr hc W.unit (by
    intro z
    by_cases hz : P.ζ z = 0
    · simp only [hz,zero_mul,abs_zero]
      positivity
    · refine le_trans ?_ (W.near t ht z hz)
      rw [abs_mul,abs_of_nonneg (P.range z).1]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (abs_nonneg _) (P.range z).2) (by positivity))
  have k := W.slices t ht
  have d := pulse_decompose (ζ:=P.ζ) (χ:=fun z => P.χ ((u^5)⁻¹ • z)) (v:=W.g 0 t)
    ((P.continuous.mul k).integrable_of_hasCompactSupport P.compact.mul_right)
    (((P.continuous.mul ((P.continuousχ.comp
      (continuous_id.const_smul ((u^5)⁻¹))).sub continuous_const)).mul k).integrable_of_hasCompactSupport
        P.compact.mul_right.mul_right)
    (W.outside_integrable hp t ⟨hh.le.trans ht.1,ht.2⟩)
  rw [CurrentWindow.full,CurrentWindow.outside,d,add_assoc]
  refine (abs_add_le _ _).trans ((add_le_add h w).trans ?_)
  have p : t ≤ 8/u := ht.2.trans (by
    rw [←div_eq_mul_inv]
    gcongr
    exact le_self_pow₀ (by linarith) (by norm_num))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left p hc)).trans_eq ?_
  field_simp
  ring

#print axioms XuGap.SelectedSector.current_time_small
#print axioms XuGap.SelectedSector.CurrentWindow.inner_bound
end XuGap.SelectedSector
