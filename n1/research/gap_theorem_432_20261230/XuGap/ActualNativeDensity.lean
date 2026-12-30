import XuGap.ActualFiniteBandUltralimitActualCuts
import XuGap.ActualNativeSquareAverage
import XuGap.ActualNativeTestColumn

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
    rw [mapHilbert_embed,_root_.zero_apply,← map_zero (embed U S e he)]
    congr 1
    apply (equiv U S e he).injective
    apply Subtype.ext
    funext i
    change (B f).data l m i (u.seq.val i)=0
    rw [h,_root_.zero_apply]
  have hh (l : ℕ) : scaledCut U S e he l (Nat.cast_nonneg l)
      ((nativeActualLimitBlocks U S e he (B f)).out m x)=0 := by
    rw [← mul_apply_eq_comp,nativeActualLimitBlocks_left,hb,_root_.zero_apply]
  exact tendsto_nhds_unique ((scaledCut_exhaust U S e he _).congr' (Eventually.of_forall hh)) tendsto_const_nhds

variable (hp : ∀ i, 0 < e i)

variable (p : V → ℕ)

variable (hB : ∀ f : V, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e (B f) j k i‖ ≤ C*(1+(j:ℝ)+k)^(p f)/(1+|(j:ℝ)-k|)^N)

end ActualUltraPreHilbert

end XuGap
