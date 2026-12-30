import SelectedSector.PositiveSeries

/-! Differentiate under the original real Haar integral. A single
local envelope works with any number of insertions. All density
zeros are treated before using the support estimate. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

variable {n : ℕ} (p : PlaquetteLaw n)

theorem PlaquetteLaw.reading_integrable (j : ℕ) (t : ℝ) :
    Integrable (fun U => Real.exp (t*p.X U) * (p.X U^j*p.w U)) (linkMeasure n) :=
  p.read_integrable j (fun x => Real.exp (t*x)) (by fun_prop)

theorem PlaquetteLaw.reading_derivative (j : ℕ) (t : ℝ) :
    HasDerivAt (p.reading j) (p.reading (j+1) t) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun b U => Real.exp (b*p.X U) * (p.X U^j*p.w U))
    (F' := fun b U => Real.exp (b*p.X U) * (p.X U^(j+1)*p.w U))
    (bound := fun U => Real.exp ((t+1)*p.X U) * (p.X U^(j+1)*p.w U))
    one_pos (Eventually.of_forall fun b => (p.reading_integrable j b).aestronglyMeasurable)
    (p.reading_integrable j t) (p.reading_integrable (j+1) t).aestronglyMeasurable
    (Eventually.of_forall fun U b hb => ?_) (p.reading_integrable (j+1) (t+1))
    (Eventually.of_forall fun U b _ => ?_)).2
  · by_cases h : p.w U = 0
    · simp [h]
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (p.insert_nonneg _ _))]
      have ht : b ≤ t+1 := by
        rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hb
        linarith only [hb.2]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht (p.range U h).1))
        (p.insert_nonneg _ _)
  · have d := (((hasDerivAt_id' b).mul_const (p.X U)).exp).mul_const (p.X U^j*p.w U)
    simpa only [one_mul,pow_succ' (p.X U),mul_assoc] using d

theorem PlaquetteLaw.tilt_derivative (t : ℝ) :
    HasDerivAt p.realTilt (p.reading 1 t) t := by
  rw [←show p.reading 0 = p.realTilt from funext p.reading_zero]
  exact p.reading_derivative 0 t

theorem PlaquetteLaw.reading_cap (j : ℕ) (t : ℝ) :
    p.reading (j+1) t ≤ ((n:ℝ)^4/4800) * p.reading j t := by
  unfold reading
  rw [←integral_const_mul]
  refine integral_mono (p.reading_integrable _ _) ((p.reading_integrable j t).const_mul _)
    fun U => ?_
  dsimp only
  by_cases h : p.w U = 0
  · simp [h]
  · rw [pow_succ' (p.X U),mul_assoc (p.X U),mul_left_comm ((n:ℝ)^4/4800)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (p.range U h).2
      (p.insert_nonneg j U)) (Real.exp_pos _).le

theorem PlaquetteLaw.reading_nonneg (j : ℕ) (t : ℝ) : 0 ≤ p.reading j t :=
  integral_nonneg fun U => mul_nonneg (Real.exp_pos _).le (p.insert_nonneg j U)

#print axioms XuGap.SelectedSector.PlaquetteLaw.reading_integrable
#print axioms XuGap.SelectedSector.PlaquetteLaw.reading_derivative
#print axioms XuGap.SelectedSector.PlaquetteLaw.tilt_derivative
#print axioms XuGap.SelectedSector.PlaquetteLaw.reading_cap
#print axioms XuGap.SelectedSector.PlaquetteLaw.reading_nonneg
end XuGap.SelectedSector
