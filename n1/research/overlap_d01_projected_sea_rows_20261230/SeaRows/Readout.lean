import SeaRows.Variation

/-! Spectral test matrices evaluate the entire height variation at one field. Their operator norm controls the same reading at every other field. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]
variable {β m : ℝ} {U : Config n} (h : Active β U m)

def Multiplier (U : Config n) (B : Op n) (w : ℝ → ℂ) : Prop :=
  ∀ c : ℝ, heightProjection U c * B = w c • heightProjection U c

theorem phase_contract {B : Op n} {w : ℝ → ℂ} (hw : Multiplier U B w)
    (hz : ∀ c ∈ spectrumRows U, ‖w c‖ = 1) : ‖B‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖act B x‖ ≤ 1 * ‖x‖
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← parseval U (act B x),← parseval U x]
  apply Finset.sum_le_sum
  intro c hc
  rw [← apply_mul,hw c,apply_smul,norm_smul,hz c hc,one_mul]

omit [NeZero n] in
theorem line_scale (a : ℂ) (A : Op n) (f g : Row n) :
    line (a • A) f g = a * line A f g := by
  rw [line_inner,line_inner,apply_smul,inner_smul_right]

omit [NeZero n] in
theorem line_zero (f g : Row n) : line (0 : Op n) f g = 0 := by
  simp [line]

theorem evaluate {B : Op n} {w : ℝ → ℂ} (hw : Multiplier U B w)
    (A : Op n) (f g : Row n) :
    line (B * A) f g = ∑ c ∈ spectrumRows U, w c * piece U A f g c := by
  rw [← uncut U (B * A)]
  apply Finset.sum_congr rfl
  intro c _
  rw [piece,piece,← mul_assoc,hw c,smul_mul_assoc,line_scale]

theorem read_bound {B : Op n} {w : ℝ → ℂ} (hw : Multiplier U B w)
    (A : Op n) (f g : Row n) : ‖line (B * A) f g‖ ≤ ‖B‖ * variation U A f g := by
  rw [evaluate hw,variation,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro c _
  rw [norm_mul]
  by_cases e : heightProjection U c = 0
  · rw [piece,e,zero_mul,line_zero,norm_zero,mul_zero,mul_zero]
  have t := norm_mul_le (heightProjection U c) B
  rw [hw c,norm_smul,mul_comm ‖w c‖] at t
  exact mul_le_mul_of_nonneg_right (le_of_mul_le_mul_left t (norm_pos_iff.mpr e)) (norm_nonneg _)

def phase (z : ℂ) : ℂ := if z = 0 then 1 else (‖z‖:ℂ) / z

theorem phase_norm (z : ℂ) : ‖phase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [phase,hz]
  rw [phase,if_neg hz,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,
    div_self (norm_ne_zero_iff.mpr hz)]

theorem phase_read (z : ℂ) : phase z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [phase,if_neg hz,div_mul_cancel₀ _ hz]

#print axioms XuGap.SeaRows.Multiplier
#print axioms XuGap.SeaRows.phase_contract
#print axioms XuGap.SeaRows.line_scale
#print axioms XuGap.SeaRows.line_zero
#print axioms XuGap.SeaRows.evaluate
#print axioms XuGap.SeaRows.read_bound
#print axioms XuGap.SeaRows.phase
#print axioms XuGap.SeaRows.phase_norm
#print axioms XuGap.SeaRows.phase_read

end XuGap.SeaRows
