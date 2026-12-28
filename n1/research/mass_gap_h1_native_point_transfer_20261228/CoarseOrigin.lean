import D4Bridge.CofinalRings

/-! The coarse estimate at outer height one already bounds
the original origin compression. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H) (e : ℕ → ℝ)
    (A : PointForm S.resolution.pieces)

theorem cut_zero (i : ℕ) :
    cutOrbit S e (fifthArray S e A) 1 i 0 = fifthArray S e A 1 1 i := by
  rw [cutOrbit,JointSpectrum.moving_eq,smul_zero,neg_zero,smul_zero,
    JointSpectrum.bandWave,JointSpectrum.move_zero,one_mul,Nat.cast_one,mul_one]
  conv => lhs; rw [fifth_square]
  exact (by simpa only [Nat.cast_one,mul_one] using
    (fifth_common S e A 1 1 i (b := e i) (by simp) (by simp)).symm)

theorem band_unit {F : Filter ℕ} (he : ∀ i, 0 < e i)
    (h : CoarseRings F (cutOrbit S e (fifthArray S e A) 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in F, ‖originOp A (e i)‖ ≤ C * (e i)^5 := by
  obtain ⟨B,hB,hb⟩ := h
  refine ⟨8/7 * B, by positivity, ?_⟩
  filter_upwards [hb] with i hi
  let T := fun j => (cut_transfer S e (fifthArray S e A) he 1 j).some
  have hr := shrink_cost T i hB hi.1 hi.2 0
  have ha := (T i).plateau (by norm_num)
  rw [Nat.cast_one,cut_zero] at ha
  simp only [deepRead,pow_zero,one_pow,ha,Nat.mul_zero,mul_one] at hr
  rw [fifth_square,_root_.norm_smul (↑((e i)⁻¹ ^ 5) : ℂ) (originOp A (e i)), Complex.norm_real,
    Real.norm_of_nonneg (by have := he i; positivity),inv_pow,
    inv_mul_eq_div,div_le_iff₀ (pow_pos (he i) 5)] at hr
  exact hr

theorem coarse_origin
    (h : CoarseRings atTop (cutOrbit S dyadicEnergy (fifthArray S dyadicEnergy A) 1)) :
    FifthBound A := by
  obtain ⟨C,hC,hb⟩ := band_unit S _ A dyadic_pos h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  refine ⟨dyadicEnergy N,32*C,dyadic_pos N,fun E h₀ hu => ?_⟩
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one h₀
    (hu.trans (dyadic_le_one N)) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hl : N ≤ n := by
    by_contra! hlt
    exact (not_le.mpr hn) (hu.trans (pow_le_pow_of_le_one
      (by norm_num) (by norm_num) (Nat.succ_le_of_lt hlt)))
  have hd : dyadicEnergy n ≤ 2 * E := by
    rw [pow_succ] at hn
    unfold dyadicEnergy
    linarith
  calc
    _ ≤ ‖originOp A (dyadicEnergy n)‖ := by
      rw [originOp,← physicalPoint_nested A hn' 0]
      exact compress_contracts (S.cut E) (originOp A (dyadicEnergy n)) (S.cut_band E).contraction
    _ ≤ C * dyadicEnergy n ^ 5 := hN n hl
    _ ≤ C * (2*E)^5 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (dyadic_pos n).le hd _) hC
    _ = _ := by ring

#print axioms XuGap.NativeSchwartz.cut_zero
#print axioms XuGap.NativeSchwartz.band_unit
#print axioms XuGap.NativeSchwartz.coarse_origin
end XuGap.NativeSchwartz
