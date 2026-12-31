import SeaMoment.TraceFloor

/-! Exponential suppression at the lower mass, including fields with a zero massless Pfaffian. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMoment

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}

variable (ay : Active β U y) (h : x ≤ y) (hx : 0 ≤ x)
include ay h hx

omit hx h in
theorem low_cost (hc : c ∈ spectrumRows U) : 0 ≤ cost x c := by
  have e := gap_to_one ay.1 hc
  rw [cost_step 0 x, show cost 0 c = c^2 by simp [cost]]
  simp only [zero_pow (by decide : 2 ≠ 0),sub_zero]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr e))

theorem exp_cost (hc : c ∈ spectrumRows U) :
    cost x c ≤ Real.exp (-(y^2-x^2)*(1-c^2)) * cost y c := by
  have k := cost_step x y c
  have u := (cost_bounds ay hc).2
  have d : 0 ≤ (y^2-x^2)*(1-c^2) :=
    mul_nonneg (by nlinarith only [hx,h]) (sub_nonneg.mpr (gap_to_one ay.1 hc))
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _)
    (cost_pos ay c).le)
  linarith only [k,mul_le_of_le_one_right d u]

theorem exp_group (hc : c ∈ spectrumRows U) :
    cost x c ^ copies U c ≤ Real.exp (-(y^2-x^2) * deficitAt U c) * cost y c ^ copies U c := by
  have e := pow_le_pow_left₀ (low_cost ay hc) (exp_cost ay h hx hc) (copies U c)
  rw [mul_pow,← Real.exp_nat_mul] at e
  unfold deficitAt
  rw [count_eq,show -(y^2-x^2)*((copies U c:ℝ)*(1-c^2)) =
    (copies U c:ℝ)*(-(y^2-x^2)*(1-c^2)) by ring]
  exact e

theorem exp_fourth :
    (vacuum U x).re^4 ≤ Real.exp (-(y^2-x^2) * deficit U) * (vacuum U y).re^4 := by
  rw [pf_product ay.1,pf_product ay.1,deficit,Finset.mul_sum,Real.exp_sum,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun c hc => pow_nonneg (low_cost ay hc) _)
    (fun c hc => exp_group ay h hx hc)

#print axioms XuGap.SeaMoment.low_cost
#print axioms XuGap.SeaMoment.exp_cost
#print axioms XuGap.SeaMoment.exp_group
#print axioms XuGap.SeaMoment.exp_fourth

end XuGap.SeaMoment
