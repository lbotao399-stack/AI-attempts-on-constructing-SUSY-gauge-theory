import XuGap.ActualFiniteBandUltralimitNativeWitness
import XuGap.ActualNativeSquareAverage
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (hp : ∀ n, 0 < e n) (B : NativeCutBlocks S e) (p : ℕ)
    (hB : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e B j k i‖ ≤ C*(1+(j:ℝ)+k)^p/(1+|(j:ℝ)-k|)^N)
theorem nativeField_point_witness (u v : ActualUltraPreHilbert U S e he) (c : ℝ) (hc : 0 < c)
    (hw : ∀ᶠ i in (U : Filter ℕ), c ≤ (⟪u.seq.val i,B.data 1 1 i (v.seq.val i)⟫_ℂ).re) :
    let T := actualJointSpectrum U S e he hp
    ∃ x : T.resolution.smooth, T.cut 1 x=(x:Hilbert U S e he) ∧
      T.cut 1 (nativeFieldAct U S e he hp B p hB x)≠0 := by
  let T := actualJointSpectrum U S e he hp
  let P := T.cut 1
  let L := nativeActualLimitBlocks U S e he B
  have hn := nativeField_true_low_nonzero U S e he B hp u v c hc hw
  change P*L.out 2*P≠0 at hn
  change ∃ x : T.resolution.smooth, P x=(x:Hilbert U S e he) ∧ P (nativeFieldAct U S e he hp B p hB x)≠0
  by_contra! h
  apply hn
  apply ContinuousLinearMap.ext
  intro y
  let x : T.resolution.smooth := ⟨P y,T.cut_smooth 1 y⟩
  have hx : P x=(x:Hilbert U S e he) := by
    change P (P y)=P y
    rw [← ContinuousLinearMap.mul_apply,T.nested le_rfl]
  have hs := actualJointSpectrum_cut_sandwich U S e he hp 1 1 (by norm_num) (by norm_num)
  have hP : scaledCut U S e he 2 (Nat.cast_nonneg 2) x=(x:Hilbert U S e he) := by
    change scaledCut U S e he 2 (Nat.cast_nonneg 2) (P y)=P y
    rw [← ContinuousLinearMap.mul_apply]
    have h' := hs.2.2.1
    norm_num at h'
    exact DFunLike.congr_fun h' y
  have hAgree := nativeActualRapidMap_aux_agreement U S e he B hp p hB 2 x hP
  have hz := h x hx
  change T.cut 1 (_ : Hilbert U S e he) = 0 at hz
  change T.cut 1 ((nativeActualRapidMapFromWindows U S e he B hp p hB).value T.resolution x)=0 at hz
  rw [hAgree] at hz
  simpa [ContinuousLinearMap.mul_apply,P,L,x,T] using hz
#print axioms XuGap.ActualUltraPreHilbert.nativeField_point_witness
end ActualUltraPreHilbert
end XuGap
