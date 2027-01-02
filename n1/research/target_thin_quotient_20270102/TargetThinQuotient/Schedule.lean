import TargetThinQuotient.Scale

/-! Only the original lower bound on cumulative growth is used. The power can be chosen after fixing the finite data. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology Real
variable {X M : ℕ → ℝ} {C c η : ℝ}
def growth (X M : ℕ → ℝ) : Prop :=
  Tendsto X atTop atTop ∧ ∃ c > 0, ∀ᶠ q in atTop, Real.exp (c * X q) ≤ M q

theorem growth_large (h : growth X M) : Tendsto M atTop atTop := by
  obtain ⟨x,c,p,g⟩ := h
  exact tendsto_atTop_mono' atTop g (Real.tendsto_exp_atTop.comp
    (x.const_mul_atTop p))

theorem power (h : growth X M) (a : 0 ≤ C) (e : 0 < η) :
    ∀ᶠ q in atTop, 1 ≤ M q ∧ 1 ≤ slow C (X q) ∧ slow C (X q) ^ 3 ≤ M q ^ η := by
  have mt := growth_large h
  obtain ⟨x,c,p,g⟩ := h
  have t := (tendsto_rpow_atTop (y := 1/4) (by norm_num)).comp x
  filter_upwards [mt.eventually (eventually_ge_atTop 1),g,x.eventually (eventually_gt_atTop 0),
    (Real.tendsto_log_atTop.comp x).eventually (eventually_ge_atTop 1),
    t.eventually (eventually_ge_atTop (192 * C / (c * η)))] with q m z u b d
  have y : 0 < M q := zero_lt_one.trans_le m
  exact ⟨m,slow_one a b,slow_bound a p e b u y ((Real.le_log_iff_exp_le y).mpr z) d⟩

end
end TargetThinQuotient

#print axioms TargetThinQuotient.growth
#print axioms TargetThinQuotient.growth_large
#print axioms TargetThinQuotient.power
