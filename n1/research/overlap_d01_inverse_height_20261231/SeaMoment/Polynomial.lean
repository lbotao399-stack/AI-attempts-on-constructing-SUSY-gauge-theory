import SeaMoment.Price

/-! A product bound for all distinct interior heights on a single configuration. -/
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
variable (px : 0 ≤ (vacuum U x).re) (py : 0 ≤ (vacuum U y).re)

theorem sum_bound {ι : Type*} (F : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ F, 0 ≤ f i) :
    1 + ∑ i ∈ F, f i ≤ ∏ i ∈ F, (1 + f i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have b := hf a (Finset.mem_insert_self _ _)
    have k : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha,Finset.prod_insert ha]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih k) (by linarith))
    nlinarith only [mul_nonneg b (Finset.sum_nonneg k)]

def allFees (U : Config n) (x : ℝ) : ℝ := ∑ c ∈ spectrumRows U, fee U x c

include ax h px py

theorem all_distinct :
    (vacuum U x).re * ∏ c ∈ spectrumRows U, (1 + (y^2-x^2)*fee U x c) ≤
    (vacuum U y).re := by
  have d := delta_pos ax h
  have k (c) (hc : c ∈ spectrumRows U) : 0 ≤ 1 + (y^2-x^2)*fee U x c :=
    add_nonneg zero_le_one (mul_nonneg d (fee_nonneg ax hc))
  rw [← pow_le_pow_iff_left₀ (mul_nonneg px (Finset.prod_nonneg k)) py (by decide : (4:ℕ) ≠ 0),
    mul_pow,pf_product ax.1,pf_product ax.1,mul_comm,← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod _ (fun _ hc => block_price ax h hc)
  exact fun c hc => mul_nonneg (pow_nonneg (k c hc) _) (pow_nonneg (cost_pos ax c).le _)

theorem all_bound :
    (y^2-x^2) * ((vacuum U x).re * allFees U x) ≤
      (vacuum U y).re - (vacuum U x).re := by
  have e := mul_le_mul_of_nonneg_left
    (sum_bound (spectrumRows U) (fun c => (y^2-x^2)*fee U x c)
      (fun _ hc => mul_nonneg (delta_pos ax h) (fee_nonneg ax hc))) px
  rw [← Finset.mul_sum] at e
  unfold allFees
  linarith only [e.trans (all_distinct ax h px py)]

#print axioms XuGap.SeaMoment.sum_bound
#print axioms XuGap.SeaMoment.allFees
#print axioms XuGap.SeaMoment.all_distinct
#print axioms XuGap.SeaMoment.all_bound

end XuGap.SeaMoment
