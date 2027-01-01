import SeaMoment.Grouping

/-! For every positive interior height keep the linear term of its entire quartet product. -/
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
variable (ax : Active β U x) (h : x ≤ y)

def fee (U : Config n) (x c : ℝ) : ℝ :=
  if c = 0 then 0 else (count U c / 4) * ((1 - c^2) / cost x c)

include ax in
theorem fee_nonneg (hc : c ∈ spectrumRows U) : 0 ≤ fee U x c := by
  unfold fee
  split
  · exact le_rfl
  have a : 0 ≤ 1-c^2 := by nlinarith [height_nonneg hc,height_unit ax hc]
  exact mul_nonneg (div_nonneg (count_nonneg _ _) (by norm_num))
    (div_nonneg a (cost_pos ax _).le)

theorem cost_step (x y c : ℝ) :
    cost y c = cost x c + (y^2-x^2)*(1-c^2) := by unfold cost; ring

include ax h

theorem delta_pos : 0 ≤ y^2 - x^2 := by nlinarith only [ax.2.1,h]

theorem cost_order (hc : c ∈ spectrumRows U) : cost x c ≤ cost y c := by
  rw [cost_step x y]
  exact le_add_of_nonneg_right (mul_nonneg (delta_pos ax h)
    (by nlinarith [height_nonneg hc,height_unit ax hc]))

theorem block_price (hc : c ∈ spectrumRows U) :
    (1 + (y^2-x^2) * fee U x c) ^ 4 * (cost x c) ^ copies U c ≤
    (cost y c) ^ copies U c := by
  have p := cost_pos ax c
  have d := delta_pos ax h
  have trivialPrice (e : fee U x c = 0) :
      (1 + (y^2-x^2) * fee U x c) ^ 4 * (cost x c) ^ copies U c ≤
      (cost y c) ^ copies U c := by
    simpa only [e,mul_zero,add_zero,one_pow,one_mul] using
      pow_le_pow_left₀ p.le (cost_order ax h hc) (copies U c)
  rcases (height_nonneg hc).eq_or_lt with a|a
  · exact trivialPrice (by simp [fee,← a])
  rcases (height_unit ax hc).eq_or_lt with b|b
  · exact trivialPrice (by simp [fee,b])
  obtain ⟨k,hk⟩ := interior_copies ax.1 a b
  let w := (y^2-x^2) * ((1-c^2) / cost x c)
  have w₀ : 0 ≤ w := mul_nonneg d (div_nonneg (by nlinarith) p.le)
  have e : (y^2-x^2) * fee U x c = (k:ℝ) * w := by
    rw [fee,if_neg a.ne',count_eq,hk]
    push_cast
    unfold w
    ring
  have ew : (1+w)*cost x c = cost y c := by
    rw [cost_step x y,add_mul,one_mul]
    unfold w
    rw [mul_assoc,div_mul_cancel₀ _ p.ne']
  have key := one_add_mul_le_pow (le_trans (by norm_num) w₀) k
  rw [e,hk,Nat.mul_comm 4 k,pow_mul,pow_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right key (by positivity))
  rw [← mul_pow,ew]

#print axioms XuGap.SeaMoment.fee
#print axioms XuGap.SeaMoment.fee_nonneg
#print axioms XuGap.SeaMoment.cost_step
#print axioms XuGap.SeaMoment.delta_pos
#print axioms XuGap.SeaMoment.cost_order
#print axioms XuGap.SeaMoment.block_price

end XuGap.SeaMoment
