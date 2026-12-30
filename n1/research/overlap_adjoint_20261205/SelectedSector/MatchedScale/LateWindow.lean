import SelectedSector.ScaleBudget

/-! Vacuum energy (15). Fix the number of extra levels at the
stationary error. Delay x afterwards, uniformly in i and N. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualU03RadiusBudget948 ActualU03SuperlogDelay948

theorem original_window (L C κ B : ℝ) (hL : 1 < L) (hc : 0 ≤ C) :
    ∃ K : ℕ, 0 < K ∧ B+2 ≤ 3 / Real.pi^2 * (K * Real.log L) ∧
      ∀ᶠ x in atTop, Delayed x (11 * Real.log L / (3 * Real.pi^2)) C K ∧
        2*κ+B < x/2 ∧ 3 / Real.pi^2 * (K * Real.log L) + B + 1 < radius x/100 := by
  have hl := Real.log_pos hL
  have h := ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
      hl).const_mul_atTop (by positivity : (0:ℝ) < 3/Real.pi^2)
  obtain ⟨K,hk,ht⟩ := ((eventually_gt_atTop 0).and (h.eventually_ge_atTop (B+2))).exists
  refine ⟨K,hk,ht,?_⟩
  filter_upwards [all_late (by positivity : 0 < 11*Real.log L/(3*Real.pi^2)) hc hk,
    eventually_gt_atTop (2*(2*κ+B)),
    radius_atTop.eventually (eventually_gt_atTop
      (100*(3/Real.pi^2*(K*Real.log L)+B+1)))] with x hx hm hr
  exact ⟨hx,by linarith only [hm],by linarith only [hr]⟩

theorem Delayed.radius_pos {x ell C : ℝ} {K : ℕ} (A : Delayed x ell C K) :
    0 < radius x := by simpa using A.all_budget.1 0

theorem Delayed.room {x ell C : ℝ} {K : ℕ} (A : Delayed x ell C K) {t : ℝ}
    (ht : t ∈ Icc 0 (radius x/64)) : |t| ≤ radius (x+(0:ℕ)*ell)/8 := by
  simp only [Nat.cast_zero,zero_mul,add_zero,abs_of_nonneg ht.1]
  linarith only [ht.2,A.radius_pos]

#print axioms XuGap.SelectedSector.original_window
#print axioms XuGap.SelectedSector.Delayed.radius_pos
#print axioms XuGap.SelectedSector.Delayed.room
end XuGap.SelectedSector
