import XuGap.ActualNativeTestColumn
import XuGap.ActualNativeSquareAverage
import XuGap.ActualFiniteBandUltralimitActualCuts
import XuGap.ActualVectorApprox
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (B : V → NativeCutBlocks S e)
variable (ha : ∀ f g l m i, (B (f+g)).data l m i=(B f).data l m i+(B g).data l m i)
variable (hs : ∀ (c : ℂ) f l m i, (B (c • f)).data l m i=c • (B f).data l m i)
theorem nativeTestColumn_zero (m : ℕ) (x : Hilbert U S e he) (f : V)
    (h : ∀ l i, (B f).data l m i=0) :
    nativeTestColumn U S e he B ha hs m x f=0 := by
  have hb (l : ℕ) : nativeLimitBlock U S e he (B f) l m=0 := by
    apply hilbert_ext_embed
    intro u
    unfold nativeLimitBlock
    rw [mapHilbert_embed,ContinuousLinearMap.zero_apply,← map_zero (embed U S e he)]
    congr 1
    apply (equiv U S e he).injective
    apply Subtype.ext
    funext i
    change (B f).data l m i (u.seq.val i)=0
    rw [h,ContinuousLinearMap.zero_apply]
  have hh (l : ℕ) : scaledCut U S e he l (Nat.cast_nonneg l)
      ((nativeActualLimitBlocks U S e he (B f)).out m x)=0 := by
    rw [← ContinuousLinearMap.mul_apply,nativeActualLimitBlocks_left,hb,ContinuousLinearMap.zero_apply]
  exact tendsto_nhds_unique ((scaledCut_exhaust U S e he _).congr' (Eventually.of_forall hh)) tendsto_const_nhds

variable (hp : ∀ i, 0 < e i)
variable (p : V → ℕ)
variable (hB : ∀ f : V, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e (B f) j k i‖ ≤ C*(1+(j:ℝ)+k)^(p f)/(1+|(j:ℝ)-k|)^N)
theorem nativeTestColumn_low_agree (x : (actualJointSpectrum U S e he hp).resolution.smooth)
    (hx : (actualJointSpectrum U S e he hp).cut 1 x=(x:Hilbert U S e he)) (f : V) :
    nativeTestColumn U S e he B ha hs 2 x f =
      (nativeFieldAct U S e he hp (B f) (p f) (hB f) x:Hilbert U S e he) := by
  have hcut : scaledCut U S e he 2 (Nat.cast_nonneg 2) x=(x:Hilbert U S e he) := by
    have hh := (actualJointSpectrum_cut_sandwich U S e he hp 1 1 (by norm_num) (by norm_num)).2.2.1
    norm_num at hh
    conv_lhs => rw [← hx]
    rw [← ContinuousLinearMap.mul_apply,hh,hx]
  exact (nativeActualRapidMap_aux_agreement U S e he (B f) hp (p f) (hB f) 2 x hcut).symm

theorem nativeTestColumn_low_approx (x : (actualJointSpectrum U S e he hp).resolution.smooth)
    (hx : (actualJointSpectrum U S e he hp).cut 1 x=(x:Hilbert U S e he))
    (L N : Submodule ℂ V)
    (hNull : ∀ f ∈ N, ∀ l i, (B f).data l 2 i=0)
    (hUCP : ∀ y : Hilbert U S e he,
      (∀ a ∈ L, ⟪y,nativeTestColumn U S e he B ha hs 2 x a⟫_ℂ=0) →
      (∀ a ∈ N, ⟪y,nativeTestColumn U S e he B ha hs 2 x a⟫_ℂ=0) →
      ∀ a : V, ⟪y,nativeTestColumn U S e he B ha hs 2 x a⟫_ℂ=0)
    (g : V) (ε : ℝ) (heps : 0 < ε) :
    ∃ f : V, f ∈ L ∧ ‖(nativeFieldAct U S e he hp (B g) (p g) (hB g) x:Hilbert U S e he)-
      nativeFieldAct U S e he hp (B f) (p f) (hB f) x‖<ε := by
  obtain ⟨f,hf,herr,_⟩ := actualVectorApprox_ofScalarUniqueness
    (nativeTestColumn U S e he B ha hs 2 x) L N
    (fun a ha' => nativeTestColumn_zero U S e he B ha hs 2 x a (hNull a ha'))
    hUCP g ε heps
  simp_rw [nativeTestColumn_low_agree U S e he B ha hs hp p hB x hx] at herr
  exact ⟨f,hf,herr⟩
#print axioms XuGap.ActualUltraPreHilbert.nativeTestColumn_zero
#print axioms XuGap.ActualUltraPreHilbert.nativeTestColumn_low_agree
#print axioms XuGap.ActualUltraPreHilbert.nativeTestColumn_low_approx
end ActualUltraPreHilbert
end XuGap
