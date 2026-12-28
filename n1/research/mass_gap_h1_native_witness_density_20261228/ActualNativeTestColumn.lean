import XuGap.ActualFiniteBandUltralimitNativeField
noncomputable section
open Filter Topology
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (B : V → NativeCutBlocks S e)
variable (ha : ∀ f g l m i, (B (f+g)).data l m i=(B f).data l m i+(B g).data l m i)
variable (hs : ∀ (c : ℂ) f l m i, (B (c • f)).data l m i=c • (B f).data l m i)
include ha in
omit [Module ℂ V] in
theorem nativeTestBlock_add (f g : V) (l m : ℕ) :
    nativeLimitBlock U S e he (B (f+g)) l m =
      nativeLimitBlock U S e he (B f) l m+nativeLimitBlock U S e he (B g) l m := by
  apply hilbert_ext_embed
  intro u
  unfold nativeLimitBlock
  simp only [ContinuousLinearMap.add_apply,mapHilbert_embed,← map_add]
  congr 1
  apply (equiv U S e he).injective
  apply Subtype.ext
  funext i
  exact DFunLike.congr_fun (ha f g l m i) (u.seq.val i)
include hs in
theorem nativeTestBlock_smul (c : ℂ) (f : V) (l m : ℕ) :
    nativeLimitBlock U S e he (B (c • f)) l m =
      c • nativeLimitBlock U S e he (B f) l m := by
  apply hilbert_ext_embed
  intro u
  unfold nativeLimitBlock
  simp only [ContinuousLinearMap.smul_apply,mapHilbert_embed,← map_smul]
  congr 1
  apply (equiv U S e he).injective
  apply Subtype.ext
  funext i
  exact DFunLike.congr_fun (hs c f l m i) (u.seq.val i)

def nativeTestColumn (m : ℕ) (x : Hilbert U S e he) : V →ₗ[ℂ] Hilbert U S e he where
  toFun f := (nativeActualLimitBlocks U S e he (B f)).out m x
  map_add' f g := by
    have h (l : ℕ) :
      scaledCut U S e he l (Nat.cast_nonneg l) ((nativeActualLimitBlocks U S e he (B (f+g))).out m x) =
        scaledCut U S e he l (Nat.cast_nonneg l)
          ((nativeActualLimitBlocks U S e he (B f)).out m x+(nativeActualLimitBlocks U S e he (B g)).out m x) := by
      rw [map_add,← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,
        ← ContinuousLinearMap.mul_apply,nativeActualLimitBlocks_left,nativeActualLimitBlocks_left,nativeActualLimitBlocks_left,
        nativeTestBlock_add U S e he B ha,ContinuousLinearMap.add_apply]
    exact tendsto_nhds_unique ((scaledCut_exhaust U S e he _).congr' (Eventually.of_forall h))
      (scaledCut_exhaust U S e he _)
  map_smul' c f := by
    have h (l : ℕ) :
      scaledCut U S e he l (Nat.cast_nonneg l) ((nativeActualLimitBlocks U S e he (B (c • f))).out m x) =
        scaledCut U S e he l (Nat.cast_nonneg l) (c • (nativeActualLimitBlocks U S e he (B f)).out m x) := by
      rw [map_smul,← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,
        nativeActualLimitBlocks_left,nativeActualLimitBlocks_left,nativeTestBlock_smul U S e he B hs,
        ContinuousLinearMap.smul_apply]
    exact tendsto_nhds_unique ((scaledCut_exhaust U S e he _).congr' (Eventually.of_forall h))
      (scaledCut_exhaust U S e he _)
#print axioms XuGap.ActualUltraPreHilbert.nativeTestBlock_add
#print axioms XuGap.ActualUltraPreHilbert.nativeTestBlock_smul
#print axioms XuGap.ActualUltraPreHilbert.nativeTestColumn
end ActualUltraPreHilbert
end XuGap
