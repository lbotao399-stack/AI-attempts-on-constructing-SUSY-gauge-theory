import D4Bridge.RateBlocks

/-! The height-one estimate and the sharp cost of passing
from a dyadic energy to the interval below it. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H) (e : ℕ → ℝ)
    (A : PointForm S.resolution.pieces) (d : ℝ)

theorem rate_cut_zero (i : ℕ) :
    cutOrbit S e (rateArray S e A d) 1 i 0 = rateArray S e A d 1 1 i := by
  rw [cutOrbit,JointSpectrum.moving_eq,smul_zero,neg_zero,smul_zero,
    JointSpectrum.bandWave,JointSpectrum.move_zero,one_mul,Nat.cast_one,mul_one]
  conv => lhs; rw [rate_square]
  exact (by simpa only [Nat.cast_one,mul_one] using
    (rate_common S e A d 1 1 i (b := e i) (by simp) (by simp)).symm)

theorem rate_unit {F : Filter ℕ} (he : ∀ i, 0 < e i)
    (h : CoarseRings F (cutOrbit S e (rateArray S e A d) 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in F, ‖originOp A (e i)‖ ≤ C * (e i)^d := by
  obtain ⟨B,hB,hb⟩ := h
  refine ⟨8/7 * B, by positivity, ?_⟩
  filter_upwards [hb] with i hi
  let T := fun j => (cut_transfer S e (rateArray S e A d) he 1 j).some
  have hr := shrink_cost T i hB hi.1 hi.2 0
  have ha := (T i).plateau (by norm_num)
  rw [Nat.cast_one,rate_cut_zero] at ha
  simp only [deepRead,pow_zero,one_pow,ha,Nat.mul_zero,mul_one] at hr
  rw [rate_square,_root_.norm_smul (↑((e i)^(-d)) : ℂ) (originOp A (e i)), Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (he i).le _),Real.rpow_neg (he i).le,
    inv_mul_eq_div,div_le_iff₀ (Real.rpow_pos_of_pos (he i) d)] at hr
  exact hr

theorem rate_spread (hd : 0 ≤ d) {N : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hN : ∀ n, N ≤ n → ‖originOp A (dyadicEnergy n)‖ ≤ C * dyadicEnergy n ^ d)
    (E : ℝ) (h₀ : 0 < E) (hu : E ≤ dyadicEnergy N) :
    ‖originOp A E‖ ≤ (C * 2^d) * E^d := by
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one h₀
    (hu.trans (dyadic_le_one N)) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hl : N ≤ n := by
    by_contra! hlt
    exact (not_le.mpr hn) (hu.trans (pow_le_pow_of_le_one
      (by norm_num) (by norm_num) (Nat.succ_le_of_lt hlt)))
  have hdist : dyadicEnergy n ≤ 2 * E := by
    rw [pow_succ] at hn
    unfold dyadicEnergy
    linarith
  calc
    _ ≤ ‖originOp A (dyadicEnergy n)‖ := by
      rw [originOp,← physicalPoint_nested A hn' 0]
      exact compress_contracts (S.cut E) (originOp A (dyadicEnergy n)) (S.cut_band E).contraction
    _ ≤ C * dyadicEnergy n ^ d := hN n hl
    _ ≤ C * (2*E)^d := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (dyadic_pos n).le hdist hd) hC
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) h₀.le,mul_assoc]

#print axioms XuGap.NativeSchwartz.rate_cut_zero
#print axioms XuGap.NativeSchwartz.rate_unit
#print axioms XuGap.NativeSchwartz.rate_spread
end XuGap.NativeSchwartz
