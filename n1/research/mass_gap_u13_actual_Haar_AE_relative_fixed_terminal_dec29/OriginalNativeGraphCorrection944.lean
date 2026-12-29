import BandData

/-! Actual original graph correction has a uniform extensive square budget.
The exact original H,C₀,b and all slot weights are preserved. -/
namespace XuGap.MagneticGrid
noncomputable section
open scoped InnerProductSpace BigOperators
open Finset Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op Config)
open XuGap.ActualMagneticGraphBound
variable {n : ℕ} [NeZero n] {U : Config n} {B : ℝ}
set_option maxHeartbeats 1800000

theorem originalGraphCorrectionSmall944 (d : Band U B) :
    2*d.b ≤ B*(n:ℝ)⁻¹^2 := by
  have hden : 0 < 1-d.b*d.b := by nlinarith [d.hb,d.hb']
  have hrest : 0 ≤ d.b*d.b+(d.A+d.b)*(d.b*d.b/(1-d.b*d.b))*(d.A+d.b) := by
    have := d.ha
    have := d.hb
    positivity
  linarith [d.small]

theorem originalGraphCorrectionSchur944 (d : Band U B) (v : Fields n) :
    ‖onFields d.C₀ v‖ ≤ d.b*‖v‖ := by
  have row (i : Slot n) : (∑ j, ‖d.C₀ i j‖) ≤ d.b := by
    refine le_trans (sum_le_sum (fun j _ => ?_)) (d.hCr i)
    exact le_mul_of_one_le_left (norm_nonneg _) (d.hw i j)
  have col (j : Slot n) : (∑ i, ‖d.C₀ i j‖) ≤ d.b := by
    refine le_trans (sum_le_sum (fun i _ => ?_)) (d.hCc j)
    exact le_mul_of_one_le_left (norm_nonneg _) (d.hw i j)
  apply le_of_sq_le_sq _ (by have := d.hb; positivity)
  rw [flatten_norm_sq,flatten_onFields,mul_pow,flatten_norm_sq]
  refine (sum_le_sum (fun i _ => scalar_row d.C₀ (flatten n v) i (row i))).trans ?_
  rw [←mul_sum,sum_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ d.hb
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (col j) (sq_nonneg _)

theorem originalGraphCorrectionExtensive944 (d : Band U B) {m:ℕ}
    (hm:m≤6*n^4) : (m:ℝ)*d.b^2/2≤3*B^2/4 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hp := originalGraphCorrectionSmall944 d
  have hB : 0≤B*(n:ℝ)⁻¹^2 := (mul_nonneg (by norm_num) d.hb).trans hp
  have hsq : (2*d.b)^2≤(B*(n:ℝ)⁻¹^2)^2 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) d.hb) hp 2
  have hmc : (m:ℝ)≤6*(n:ℝ)^4 := by exact_mod_cast hm
  have h1 := mul_le_mul_of_nonneg_right hmc (sq_nonneg d.b)
  have h2 := mul_le_mul_of_nonneg_left hsq (show (0:ℝ)≤(n:ℝ)^4 by positivity)
  rw [mul_pow, mul_pow, show (2:ℝ)^2=4 by norm_num, ←pow_mul] at h2
  have he : (n:ℝ)^4 * (B^2 * ((n:ℝ)⁻¹)^4) = B^2 := by field_simp
  rw [show 2*2=4 by decide,he] at h2
  nlinarith only [h1,h2]

#print axioms originalGraphCorrectionSmall944
#print axioms originalGraphCorrectionSchur944
#print axioms originalGraphCorrectionExtensive944
end
end XuGap.MagneticGrid
