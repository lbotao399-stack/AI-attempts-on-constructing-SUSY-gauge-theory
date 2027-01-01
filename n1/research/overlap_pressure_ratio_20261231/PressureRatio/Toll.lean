import PressureRatio.Weights

/-! Price of changing a damping weight on a matched positive ratio. This comparison is independent of the regularizing offset. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace PressureRatio

variable {X : Model} {u : ℕ → ℝ} {t x H r e : ℝ} {i : ℕ} {c : ℕ → ℕ}

theorem damp_comparison {a b q : ℝ} (p : 0 < a) (p' : 0 < b) (h : a ≤ 1)
    (h' : b ≤ 1) (d : 0 ≤ q) :
    b * VacuumShare.damp (a*q) ≤ VacuumShare.damp (b*q) := by
  have u : VacuumShare.damp (a*q) ≤ VacuumShare.damp q := by
    unfold VacuumShare.damp
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    linarith [mul_le_of_le_one_left d h]
  apply (mul_le_mul_of_nonneg_left u p'.le).trans
  unfold VacuumShare.damp
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (add_le_add_left (mul_le_of_le_one_left d h') _)

theorem price_step {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : 0 < t) (h : t ≤ 1) (z : t*a ≤ b) :
    Real.log (b+1) - Real.log b ≤ Real.log (a+1) - Real.log a - Real.log t := by
  rw [← Real.log_div (by positivity) hb.ne',← Real.log_div (by positivity) ha.ne',
    ← Real.log_div (by positivity) p.ne',div_div]
  apply Real.log_le_log (by positivity)
  apply (div_le_div_iff₀ hb (by positivity)).2
  nlinarith [mul_le_of_le_one_right ha.le h, mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right ha.le h) hb.le]

theorem damp_price {a b q w : ℝ} (p : 0 < a) (p' : 0 < b) (h : a ≤ 1) (h' : b ≤ 1)
    (d : 0 ≤ q) (hw : 0 < w) :
    Real.log (VacuumShare.damp (b*q)+(w+1)) - Real.log (VacuumShare.damp (b*q)+w) ≤
      Real.log (VacuumShare.damp (a*q)+(w+1)) - Real.log (VacuumShare.damp (a*q)+w) - Real.log b := by
  simp only [← add_assoc]
  apply price_step (by unfold VacuumShare.damp; positivity) (by unfold VacuumShare.damp; positivity) p' h'
  rw [mul_add]
  exact add_le_add (damp_comparison p p' h h' d) (mul_le_of_le_one_left hw.le h')

end PressureRatio

#print axioms PressureRatio.damp_comparison
#print axioms PressureRatio.price_step
#print axioms PressureRatio.damp_price
