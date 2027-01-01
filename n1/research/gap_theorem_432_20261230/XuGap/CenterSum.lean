import XuGap.RecoverCentered
import XuGap.TransferBand

/-!
# Exact summation for any strictly positive transfer power

Both the outer plateau and every annular difference are applied
to the actual orbit. The low-transfer limit is proved separately
for each external band.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {D : Type*} [AddCommGroup D] [Module ℂ D] {E : EnergyPieces D H}

variable [CompleteSpace H] {T : VacuumTranslations H} {F : PointForm E}
    {A : Momentum → H →L[ℂ] H} {e C q : ℝ}

def shrinkingTransfer (e : ℝ) (j : ℕ) := e * ((1:ℝ)/4)^j

theorem shrinkingTransfer_pos (he : 0 < e) (j : ℕ) :
    0 < shrinkingTransfer e j := by unfold shrinkingTransfer; positivity

theorem shrinkingTransfer_succ (e : ℝ) (j : ℕ) :
    shrinkingTransfer e (j+1) = shrinkingTransfer e j / 4 := by
  rw [shrinkingTransfer,shrinkingTransfer,pow_succ]
  ring

theorem shrinkingTransfer_limit (e : ℝ) :
    Tendsto (shrinkingTransfer e) atTop (𝓝 0) := by
  unfold shrinkingTransfer
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num)).const_mul e

theorem shrinkingTransfer_ratio (he : 0 < e) (q : ℝ) (j : ℕ) :
    (shrinkingTransfer e j/e)^q = ((1/4:ℝ)^q)^j := by
  rw [shrinkingTransfer,mul_div_cancel_left₀ _ he.ne',← Real.rpow_natCast_mul (by norm_num),
    mul_comm (j:ℝ) q,Real.rpow_mul_natCast (by norm_num)]

theorem CenteredBand.sum (a : CenteredBand T F A) (S : TransferBand e A)
    (he : 0 < e) (hq : 0 < q)
    (h : ∀ τ : ℝ, 0 < τ → τ ≤ e →
      ‖shellRead centerRing.test τ A‖ ≤ C*(τ/e)^q) :
    Tendsto (fun j => shellRead centerTest.test (shrinkingTransfer e j) A) atTop (𝓝 0) ∧
      ‖A 0‖ ≤ C / (1 - (1/4:ℝ)^q) := by
  have hh (j : ℕ) (x : Momentum) :
      ‖shellRead centerTest.test (shrinkingTransfer e j) (fun y => A (x+y)) -
        shellRead centerTest.test (shrinkingTransfer e (j+1)) (fun y => A (x+y))‖ ≤
        C*((1/4:ℝ)^q)^j := by
    rw [S.translate a.regular,S.translate a.regular,← map_sub,
      shrinkingTransfer_succ,S.step,← shrinkingTransfer_ratio he]
    refine ((S.shift x).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (S.norm x)).trans (h _ (shrinkingTransfer_pos he j) ?_))
    exact mul_le_of_le_one_right he.le (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨ht,hb⟩ := a.recover centerTest.test (shrinkingTransfer_pos he)
    (shrinkingTransfer_limit e) (by positivity)
    (Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) hq) hh
  specialize hb 0
  rw [show shrinkingTransfer e 0 = e by simp [shrinkingTransfer],S.plateau he,
    pow_zero,mul_one] at hb
  exact ⟨ht,hb⟩

end XuGap
