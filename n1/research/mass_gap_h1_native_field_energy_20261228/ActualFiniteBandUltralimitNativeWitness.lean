import XuGap.ActualFiniteBandUltralimitNativeField
import XuGap.ActualFiniteBandUltralimitActualCuts

/-! The original low-band nonzero matrix witness survives in the actual
closed spectral projection, without requiring the componentwise sharp
cut to agree at atoms. -/
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (B : NativeCutBlocks S e)

set_option maxHeartbeats 800000 in
theorem nativeField_true_low_nonzero (hp : ∀ n, 0 < e n)
    (u v : ActualUltraPreHilbert U S e he) (c : ℝ) (hc : 0 < c)
    (hw : ∀ᶠ i in (U : Filter ℕ), c ≤ (⟪u.seq.val i,B.data 1 1 i (v.seq.val i)⟫_ℂ).re) :
    (actualJointSpectrum U S e he hp).cut 1 *
      (nativeActualLimitBlocks U S e he B).out 2 *
      (actualJointSpectrum U S e he hp).cut 1 ≠ 0 := by
  let P := scaledCut U S e he ((1:ℕ):ℝ) (Nat.cast_nonneg 1)
  let Q := (actualJointSpectrum U S e he hp).cut 1
  let X := nativeActualLimitBlocks U S e he B
  have hnonzero : nativeLimitBlock U S e he B 1 1 ≠ 0 := by
    unfold nativeLimitBlock
    exact mapHilbert_ne_zero_of_witness U S e he _ _ _ _ u v hc hw
  have hs := actualJointSpectrum_cut_sandwich U S e he hp 1 1 (by norm_num) (by norm_num)
  have hP : P*Q=P := by simpa only [P,Q,Nat.cast_one] using hs.2.1
  have hQ : Q*P=P := by simpa only [P,Q,Nat.cast_one] using hs.1
  have hleft : P*X.out 2 = nativeLimitBlock U S e he B 1 2 :=
    nativeActualLimitBlocks_left U S e he B 1 2
  have hright : nativeLimitBlock U S e he B 1 2*P = nativeLimitBlock U S e he B 1 1 :=
    nativeLimitBlock_right U S e he B 1 (by decide : (1:ℕ) ≤ 2)
  intro hzero
  change Q*X.out 2*Q=0 at hzero
  have h : P*(Q*X.out 2*Q)*P = 0 := by rw [hzero,mul_zero,zero_mul]
  apply hnonzero
  calc
    nativeLimitBlock U S e he B 1 1 = P*X.out 2*P := by rw [hleft,hright]
    _ = (P*Q)*X.out 2*(Q*P) := by rw [hP,hQ]
    _ = P*(Q*X.out 2*Q)*P := by simp only [mul_assoc]
    _ = 0 := h



end ActualUltraPreHilbert
#print axioms XuGap.ActualUltraPreHilbert.nativeField_true_low_nonzero
end XuGap
