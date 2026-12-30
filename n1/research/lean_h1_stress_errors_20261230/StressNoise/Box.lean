import Calibration.Curve

/-! Exact least value on a bounded interval, including negative curvature and two endpoints. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.StressNoise

set_option maxHeartbeats 600000

open XuGap.VacuumStress Calibration

def leftValue (p : Curve) (k : ℝ) : ℝ := min (quad p (-k)) (quad p k)

def inside (p : Curve) (k : ℝ) : Prop := 0 < p.a ∧ |minimumScale p| ≤ k

def lowest (p : Curve) (k : ℝ) : ℝ :=
  if inside p k then residual p else leftValue p k

theorem realized (p : Curve) {k : ℝ} (hk : 0 ≤ k) :
    ∃ x, |x| ≤ k ∧ lowest p k = quad p x := by
  unfold lowest
  split
  · rename_i h
    exact ⟨minimumScale p,h.2,(optimal ⟨h.1.le,fun h0 => (h.1.ne' h0).elim⟩).symm⟩
  unfold leftValue
  rcases le_total (quad p (-k)) (quad p k) with h|h
  · exact ⟨-k,by rw [abs_neg,abs_of_nonneg hk],min_eq_left h⟩
  · exact ⟨k,by rw [abs_of_nonneg hk],min_eq_right h⟩

theorem boundary (p : Curve) {x k : ℝ} (hx : |x| ≤ k)
    (h : ¬inside p k) : leftValue p k ≤ quad p x := by
  have hx' := abs_le.mp hx
  have hk := (abs_nonneg x).trans hx
  have neg : p.a*(x-k)^2 + (2*p.a*k+2*p.b)*(x-k) = quad p x - quad p k := by
    unfold quad
    ring
  have pos : p.a*(x+k)^2 + (2*p.b-2*p.a*k)*(x+k) = quad p x - quad p (-k) := by
    unfold quad
    ring
  rcases le_or_gt p.a 0 with ha|ha
  · have hm := mul_nonneg_of_nonpos_of_nonpos ha
      (sub_nonpos.mpr (show x^2 ≤ k^2 by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2))
    unfold leftValue quad
    rcases le_total 0 p.b with hb|hb
    · apply min_le_of_left_le
      nlinarith [mul_nonneg hb (sub_nonneg.mpr hx'.1)]
    · apply min_le_of_right_le
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hb (sub_nonneg.mpr hx'.2)]
  · have hout : k < |minimumScale p| := lt_of_not_ge fun he => h ⟨ha,he⟩
    rcases lt_abs.mp hout with h₁|h₁
    · have hh := (lt_div_iff₀ ha).mp h₁
      apply min_le_of_right_le
      rw [← sub_nonneg,← neg]
      exact add_nonneg (mul_nonneg ha.le (sq_nonneg _))
        (mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr hx'.2))
    · have hh := (div_lt_iff₀ ha).mp (show minimumScale p < -k by linarith only [h₁])
      apply min_le_of_left_le
      rw [← sub_nonneg,← pos]
      exact add_nonneg (mul_nonneg ha.le (sq_nonneg _))
        (mul_nonneg (by linarith) (by linarith [hx'.1]))

theorem lowest_le (p : Curve) {x k : ℝ} (hx : |x| ≤ k) :
    lowest p k ≤ quad p x := by
  unfold lowest
  split
  · rename_i h
    exact residual_le ⟨h.1.le,fun h0 => (h.1.ne' h0).elim⟩ x
  · exact boundary p hx ‹_›

#print axioms XuGap.StressNoise.leftValue
#print axioms XuGap.StressNoise.inside
#print axioms XuGap.StressNoise.lowest
#print axioms XuGap.StressNoise.realized
#print axioms XuGap.StressNoise.boundary
#print axioms XuGap.StressNoise.lowest_le

end XuGap.StressNoise
