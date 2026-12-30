import StressNoise.Sharp

/-! An expanding window or unbounded minimization can absorb a spurious divergent reciprocal slope. The three raw readings converge uniformly as the slope tends to zero. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.StressNoise

set_option maxHeartbeats 600000

open XuGap.VacuumStress Calibration

def flat : Curve := ⟨0,0,1⟩

def moving (h : ℝ) : Curve := ⟨h^2,-h,1⟩

theorem moving_eq (h x : ℝ) : quad (moving h) x = (h*x-1)^2 := by
  unfold quad moving
  ring

theorem moving_true {h : ℝ} (hh : 0 < h) :
    Calibration.residual (moving h) = 0 ∧ quad (moving h) h⁻¹ = 0 := by
  constructor
  · simp [Calibration.residual,moving,div_self (pow_ne_zero 2 hh.ne')]
  · rw [moving_eq,mul_inv_cancel₀ hh.ne',sub_self]
    norm_num

theorem spurious {k h : ℝ} (hh : 0 < h) (hu : h ≤ 1/3) (hk : h⁻¹ ≤ k) :
    accurate (read (moving h)) flat (6*h) ∧
    lowest (moving h) k = 0 ∧ lowest flat k = 1 := by
  have he : |h⁻¹| ≤ k := by rwa [abs_of_pos (inv_pos.mpr hh)]
  refine ⟨?_,?_,?_⟩
  · unfold accurate read flat moving quad
    dsimp only
    refine ⟨?_,?_,?_⟩ <;> apply abs_le.mpr <;> constructor <;> nlinarith [sq_nonneg h]
  · refine le_antisymm ((lowest_le _ he).trans_eq (moving_true hh).2) ?_
    obtain ⟨x,_,hx⟩ := realized (moving h) ((abs_nonneg _).trans he)
    rw [hx,moving_eq]
    exact sq_nonneg _
  · simp [lowest,flat,inside,leftValue,quad]

theorem discontinuous {δ : ℝ} (hd : 0 < δ) :
    ∃ p : Curve, (∀ x, 0 ≤ quad p x) ∧ (∀ x, 0 ≤ quad flat x) ∧
      accurate (read p) flat δ ∧ Calibration.residual flat - Calibration.residual p = 1 := by
  let h := min (δ/6) (1/3)
  have hh : 0 < h := by unfold h; positivity
  have hl : 6*h ≤ δ := by linarith [show h ≤ δ/6 from min_le_left _ _]
  obtain ⟨⟨ha,hb,hc⟩,_,_⟩ := spurious hh (min_le_right _ _) le_rfl
  refine ⟨moving h,fun x => ?_,fun x => ?_,⟨ha.trans hl,hb.trans hl,hc.trans hl⟩,?_⟩
  · rw [moving_eq]
    exact sq_nonneg _
  · simp [flat,quad]
  · rw [(moving_true hh).1]
    simp [Calibration.residual,flat]

#print axioms XuGap.StressNoise.flat
#print axioms XuGap.StressNoise.moving
#print axioms XuGap.StressNoise.moving_eq
#print axioms XuGap.StressNoise.moving_true
#print axioms XuGap.StressNoise.spurious
#print axioms XuGap.StressNoise.discontinuous

end XuGap.StressNoise
