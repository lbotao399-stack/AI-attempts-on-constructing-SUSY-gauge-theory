import XuGap.ActualMultiplierLimit
import XuGap.ActualCylinderPartition
noncomputable section
open Filter Topology Metric Set
open scoped SchwartzMap ContDiff ENat
namespace XuGap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def actualUnitBump : ContDiffBump (0:E) := ⟨1,2,by norm_num,by norm_num⟩

def actualScaledProjection (P : Momentum →L[ℝ] E) (n : ℕ) :=
  (((n:ℝ)+1)*(1+‖P‖))⁻¹ • P

omit [FiniteDimensional ℝ E] in
theorem actualScaledProjection_norm (P : Momentum →L[ℝ] E) (n : ℕ) :
    ‖actualScaledProjection P n‖ ≤ ((n:ℝ)+1)⁻¹ := by
  unfold actualScaledProjection
  apply (ContinuousLinearMap.opNorm_smul_le _ _).trans
  rw [Real.norm_of_nonneg (by positivity)]
  have hp : ‖P‖/(1+‖P‖)≤1 := (div_le_one (by positivity)).2 (by linarith [ContinuousLinearMap.opNorm_nonneg P])
  rw [mul_inv]
  calc
    _ = ((n:ℝ)+1)⁻¹*(‖P‖/(1+‖P‖)) := by rw [div_eq_mul_inv]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hp

def actualProjectionBump (P : Momentum →L[ℝ] E) (n : ℕ) (x : Momentum) : ℂ :=
  ↑((actualUnitBump : ContDiffBump (0:E)) (actualScaledProjection P n x))

theorem actualProjectionBump_temperate (P : Momentum →L[ℝ] E) (n : ℕ) :
    (actualProjectionBump P n).HasTemperateGrowth :=
  actualCompactMultiplier_temperate (actualScaledProjection P n) _
    (Complex.ofRealCLM.contDiff.comp (actualUnitBump.contDiff (n:=⊤)))
    (actualUnitBump.hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp))

theorem actualProjectionBump_plateau (P : Momentum →L[ℝ] E) (n : ℕ) (x : Momentum)
    (hx : ‖x‖<(n:ℝ)+1) : actualProjectionBump P n =ᶠ[𝓝 x] fun _ => (1:ℂ) := by
  have hnorm : ‖actualScaledProjection P n x‖ < 1 := calc
    _ ≤ ‖actualScaledProjection P n‖*‖x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ((n:ℝ)+1)⁻¹*‖x‖ := mul_le_mul_of_nonneg_right (actualScaledProjection_norm P n) (norm_nonneg _)
    _ < 1 := by
      rw [mul_comm,← div_eq_mul_inv,div_lt_one (by positivity)]
      exact hx
  have hmem : actualScaledProjection P n x ∈ ball (0:E) ((actualUnitBump : ContDiffBump (0:E)).rIn) := by
    rw [mem_ball,dist_zero_right]
    exact hnorm
  filter_upwards [(actualScaledProjection P n).continuous.continuousAt.eventually
    (isOpen_ball.mem_nhds hmem)] with y hy
  unfold actualProjectionBump
  rw [actualUnitBump.one_of_mem_closedBall (ball_subset_closedBall hy)]
  simp

theorem actualProjectionBump_support (P : Momentum →L[ℝ] E) (n : ℕ) :
    Function.support (actualProjectionBump P n) ⊆
      P ⁻¹' ball 0 (2*((n:ℝ)+1)*(1+‖P‖)) := by
  intro x hx
  rw [Set.mem_preimage,mem_ball,dist_zero_right]
  have hh : actualScaledProjection P n x ∈ Function.support (actualUnitBump : ContDiffBump (0:E)) := by
    intro hz
    apply hx
    unfold actualProjectionBump
    rw [hz]
    simp
  rw [actualUnitBump.support_eq,mem_ball,dist_zero_right] at hh
  change ‖actualScaledProjection P n x‖<2 at hh
  unfold actualScaledProjection at hh
  rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity),mul_comm,← div_eq_mul_inv,
    div_lt_iff₀ (by positivity)] at hh
  convert hh using 1; ring

#print axioms XuGap.actualScaledProjection_norm
#print axioms XuGap.actualProjectionBump_temperate
#print axioms XuGap.actualProjectionBump_plateau
#print axioms XuGap.actualProjectionBump_support
end XuGap
