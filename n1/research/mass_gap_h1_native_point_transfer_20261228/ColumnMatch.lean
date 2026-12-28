import D4Bridge.ShortTransfer
import XuGap.ActualOriginalLocalPair

/-!
# Low inputs see only the second original column

The laboratory comparison is on the original space, on vectors, before
the ultralimit. The general Schwartz test need not come with an adjoint
local field. Only the compact test has to be realized by a local pair.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ i, 0 ≤ e i)
    (B : SpaceTest → NativeCutBlocks S e)
    (D : ℕ → ℕ → ℕ → H →L[ℂ] H)
variable (hp : ∀ i, 0 < e i) (U : Ultrafilter ℕ)


/-- Equality of the full columns can be tested at every finite cutoff. -/
theorem column_eq (A C : NativeCutBlocks S e) (m : ℕ)
    (h : ∀ l i v, A.data l m i v = C.data l m i v) :
    (nativeActualLimitBlocks U S e he A).out m =
      (nativeActualLimitBlocks U S e he C).out m := by
  have hb (l : ℕ) : nativeLimitBlock U S e he A l m = nativeLimitBlock U S e he C l m := by
    apply hilbert_ext_embed
    intro u
    unfold nativeLimitBlock
    rw [mapHilbert_embed,mapHilbert_embed]
    congr 1
    apply (equiv U S e he).injective
    apply Subtype.ext
    funext i
    exact h l i (u.seq.val i)
  apply tendsto_nhds_unique (nativeActualLimitBlocks U S e he A |>.out_tendsto m)
  exact ((nativeActualLimitBlocks U S e he C).out_tendsto m).congr'
    (Eventually.of_forall fun l => (hb l).symm)

theorem local_column (A : NativeCutBlocks S e) (L : OriginalLocalPair S e he)
    (hl : ∀ l i v, originalNativeFieldBlock S e L.F l 2 i v = A.data l 2 i v)
    (x : (actualJointSpectrum U S e he hp).resolution.smooth)
    (hx : (actualJointSpectrum U S e he hp).cut 1 x=(x:Hilbert U S e he)) :
    (nativeActualLimitBlocks U S e he A).out 2 x =
      (L.act U S e he hp x : Hilbert U S e he) := by
  let C := actualOriginalNativeBlocks S e he L.F L.hF L.hFt
  have hcut : scaledCut U S e he 2 (Nat.cast_nonneg 2) x=(x:Hilbert U S e he) := by
    have hh := (actualJointSpectrum_cut_sandwich U S e he hp 1 1 (by norm_num) (by norm_num)).2.2.1
    norm_num at hh
    conv_lhs => rw [← hx]
    rw [← ContinuousLinearMap.mul_apply,hh,hx]
  rw [← column_eq S e he U C A 2 hl]
  exact (nativeActualRapidMap_aux_agreement U S e he C hp L.p L.hB 2 x hcut).symm

#print axioms XuGap.NativeSchwartz.column_eq
#print axioms XuGap.NativeSchwartz.local_column
end XuGap.NativeSchwartz
