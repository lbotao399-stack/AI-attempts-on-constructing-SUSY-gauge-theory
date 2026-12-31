import TargetProductPeriods.Compensation

/-! Recover each bound with the actual vacuum denominator, allowing dependence on the period. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

variable {P : Path c N a β Z} {w : ℕ → ℕ → ℂ} {Δ : ℕ → ℂ}

theorem WeightedOrders.marked (B : WeightedOrders P w) (h : VacuumLimit P w Δ) :
    MarkedOrders P := by
  intro k hk l hw D hD
  obtain ⟨s,hs⟩ := B k hk l hw D hD
  refine ⟨s,?_⟩
  filter_upwards [hs,h] with m hm ht
  obtain ⟨C,hC,hb⟩ := hm
  have hd := half_pos (norm_pos_iff.mpr ht.1)
  refine ⟨C/(‖Δ m‖/2),div_nonneg hC hd.le,?_⟩
  filter_upwards [hb,norm_sandwich ht.1 ht.2] with n hn hn'
  intro u hu
  have hw' : 0 < ‖w m n‖ := norm_pos_iff.mpr (left_ne_zero_of_mul
    (norm_pos_iff.mp (hd.trans hn'.1)))
  apply le_of_mul_le_mul_left _ hw'
  rw [← norm_mul, mul_left_comm,← norm_mul]
  refine (hn u hu).trans ?_
  have hu' := Finset.prod_nonneg (s := Finset.univ) fun i _ =>
    apply_nonneg (gauge (s i)) (u i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn'.1.le
    (mul_nonneg (div_nonneg hC hd.le) hu'))
  rw [mul_right_comm,div_mul_cancel₀ _ hd.ne']

theorem MarkedOrders.weighted (B : MarkedOrders P) (h : VacuumLimit P w Δ) :
    WeightedOrders P w := by
  intro k hk l hw D hD
  obtain ⟨s,hs⟩ := B k hk l hw D hD
  refine ⟨s,?_⟩
  filter_upwards [hs,h] with m hm ht
  obtain ⟨C,hC,hb⟩ := hm
  refine ⟨C * (2 * ‖Δ m‖),by positivity,?_⟩
  filter_upwards [hb,norm_sandwich ht.1 ht.2] with n hn hn'
  intro u hu
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (hn u hu) (norm_nonneg _)).trans ?_
  rw [mul_left_comm,← norm_mul,mul_right_comm C (2 * ‖Δ m‖)]
  exact mul_le_mul_of_nonneg_left hn'.2.le
    (mul_nonneg hC (Finset.prod_nonneg fun _ _ => apply_nonneg _ _))

end
end TargetReconstruction.UniformOrder
