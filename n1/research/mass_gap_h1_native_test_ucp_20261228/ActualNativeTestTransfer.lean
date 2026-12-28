import XuGap.ActualNativeTestColumn
import XuGap.ActualNativeTranslationField
import XuGap.ActualFiniteBandUltralimitActualCuts
noncomputable section
open Filter Topology
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
variable (hp : ∀ i, 0 < e i)
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (B : V → NativeCutBlocks S e)
variable (ha : ∀ f g l m i, (B (f+g)).data l m i=(B f).data l m i+(B g).data l m i)
variable (hs : ∀ (c : ℂ) f l m i, (B (c • f)).data l m i=c • (B f).data l m i)
theorem nativeTestColumn_shift (f f' : V) (z : FourMomentum) (m : ℕ) (x : Hilbert U S e he)
    (h : ∀ l m i, (B f').data l m i*S.U ((e i)⁻¹ • z)=S.U ((e i)⁻¹ • z)*(B f).data l m i) :
    nativeTestColumn U S e he B ha hs m ((actualJointSpectrum U S e he hp).U z x) f' =
      (actualJointSpectrum U S e he hp).U z (nativeTestColumn U S e he B ha hs m x f) := by
  let T := actualJointSpectrum U S e he hp
  let W := scaledTranslation U S e he z
  rw [show T.U z=W from actualJointSpectrum_translation U S e he hp z]
  change (nativeActualLimitBlocks U S e he (B f')).out m (W x)=
    W ((nativeActualLimitBlocks U S e he (B f)).out m x)
  have heq (l : ℕ) :
    scaledCut U S e he l (Nat.cast_nonneg l) ((nativeActualLimitBlocks U S e he (B f')).out m (W x)) =
    scaledCut U S e he l (Nat.cast_nonneg l) (W ((nativeActualLimitBlocks U S e he (B f)).out m x)) := by
    rw [← ContinuousLinearMap.mul_apply (scaledCut U S e he l (Nat.cast_nonneg l)),
      nativeActualLimitBlocks_left,← ContinuousLinearMap.mul_apply,
      nativeLimitBlock_translation U S e he (B f) (B f') z h,
      ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply (scaledCut U S e he l (Nat.cast_nonneg l)),
      (scaledCut_translation_commute U S e he l z).eq,ContinuousLinearMap.mul_apply,
      ← ContinuousLinearMap.mul_apply (scaledCut U S e he l (Nat.cast_nonneg l)),nativeActualLimitBlocks_left]
  exact tendsto_nhds_unique ((scaledCut_exhaust U S e he _).congr' (Eventually.of_forall heq)) (scaledCut_exhaust U S e he _)

theorem nativeTestColumn_outputCut (f : V) (m R : ℕ) (x : Hilbert U S e he)
    (h : ∀ l i, S.cut (e i*R)*(B f).data l m i=(B f).data l m i) :
    (actualJointSpectrum U S e he hp).cut R (nativeTestColumn U S e he B ha hs m x f)=
      nativeTestColumn U S e he B ha hs m x f := by
  have hb (l : ℕ) : scaledCut U S e he R (Nat.cast_nonneg R)*nativeLimitBlock U S e he (B f) l m =
      nativeLimitBlock U S e he (B f) l m := by
    apply hilbert_ext_embed
    intro u
    unfold scaledCut nativeLimitBlock
    simp only [ContinuousLinearMap.mul_apply,mapHilbert_embed]
    congr 1
    apply (equiv U S e he).injective
    apply Subtype.ext
    funext i
    exact DFunLike.congr_fun (h l i) (u.seq.val i)
  let T := actualJointSpectrum U S e he hp
  let L := nativeActualLimitBlocks U S e he (B f)
  let P := scaledCut U S e he R (Nat.cast_nonneg R)
  have hOut : P*L.out m=L.out m := by
    have hh := actualCLM_left_tendsto P (L.out_tendsto m)
    exact tendsto_nhds_unique (hh.congr' (Eventually.of_forall fun l => hb l)) (L.out_tendsto m)
  have hSand := (actualJointSpectrum_cut_sandwich U S e he hp R 1 (by positivity) one_pos).1
  change T.cut R (L.out m x)=L.out m x
  calc
    _ = T.cut R (P (L.out m x)) := by rw [← ContinuousLinearMap.mul_apply P, hOut]
    _ = P (L.out m x) := DFunLike.congr_fun hSand _
    _ = _ := DFunLike.congr_fun hOut _
#print axioms XuGap.ActualUltraPreHilbert.nativeTestColumn_shift
#print axioms XuGap.ActualUltraPreHilbert.nativeTestColumn_outputCut
end ActualUltraPreHilbert
end XuGap
