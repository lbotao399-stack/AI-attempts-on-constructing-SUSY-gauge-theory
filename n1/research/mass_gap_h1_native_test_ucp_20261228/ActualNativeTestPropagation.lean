import XuGap.ActualNativeTestTransfer
import XuGap.ActualAnalyticMatrixUniqueness
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
variable (hp : ∀ i, 0 < e i)
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (B : V → NativeCutBlocks S e)
variable (ha : ∀ f g l m i, (B (f+g)).data l m i=(B f).data l m i+(B g).data l m i)
variable (hs : ∀ (c : ℂ) f l m i, (B (c • f)).data l m i=c • (B f).data l m i)
variable (shift : FourMomentum → V → V)
variable (hCov : ∀ z f l m i, (B (shift z f)).data l m i*S.U ((e i)⁻¹ • z)=S.U ((e i)⁻¹ • z)*(B f).data l m i)
include hCov in
theorem nativeTestColumn_shifted_read (f : V) (z : FourMomentum) (m : ℕ) (x : Hilbert U S e he) :
    nativeTestColumn U S e he B ha hs m x (shift z f) =
      (actualJointSpectrum U S e he hp).U z ((nativeActualLimitBlocks U S e he (B f)).out m
        ((actualJointSpectrum U S e he hp).U (-z) x)) := by
  let T := actualJointSpectrum U S e he hp
  have h := nativeTestColumn_shift U S e he hp B ha hs f (shift z f) z m (T.U (-z) x) (hCov z f)
  have heq : T.U z (T.U (-z) x)=x := by
    rw [← ContinuousLinearMap.mul_apply,← T.U_add,add_neg_cancel,T.U_zero,ContinuousLinearMap.one_apply]
  change nativeTestColumn U S e he B ha hs m (T.U z (T.U (-z) x)) (shift z f) = _ at h
  rw [heq] at h
  exact h

include hCov in
theorem nativeTestColumn_timePropagation (f : V) (x y : Hilbert U S e he)
    (hx : (actualJointSpectrum U S e he hp).cut 1 x=x)
    (δ : ℝ) (hδ : 0<δ)
    (hzero : ∀ s : ℝ, -δ<s → s<δ →
      ⟪y,nativeTestColumn U S e he B ha hs 2 x (shift (s • coordinateAxis 0) f)⟫_ℂ=0) :
    ∀ s : ℝ, ⟪y,nativeTestColumn U S e he B ha hs 2 x (shift (s • coordinateAxis 0) f)⟫_ℂ=0 := by
  let T := actualJointSpectrum U S e he hp
  let A := (nativeActualLimitBlocks U S e he (B f)).out 2
  have hh (s : ℝ) : nativeTestColumn U S e he B ha hs 2 x (shift (s • coordinateAxis 0) f) =
      T.U (s • coordinateAxis 0) (A (T.U ((-s) • coordinateAxis 0) x)) := by
    rw [nativeTestColumn_shifted_read U S e he hp B ha hs shift hCov,neg_smul]
  intro s
  rw [hh]
  exact actualTimeMatrix_real_zero T 1 zero_le_one A x y hx δ hδ
    (fun t h1 h2 => by rw [← hh]; exact hzero t h1 h2) s

include hCov in
theorem nativeTestColumn_spatialPropagation (f : V) (j : Fin 4) (R : ℕ) (x y : Hilbert U S e he)
    (hx : (actualJointSpectrum U S e he hp).cut 1 x=x)
    (hTransfer : ∀ l i, S.cut (e i*R)*(B f).data l 2 i=(B f).data l 2 i)
    (δ : ℝ) (hδ : 0<δ)
    (hzero : ∀ s : ℝ, -δ<s → s<δ →
      ⟪y,nativeTestColumn U S e he B ha hs 2 x (shift (s • coordinateAxis j) f)⟫_ℂ=0) :
    ∀ s : ℝ, ⟪y,nativeTestColumn U S e he B ha hs 2 x (shift (s • coordinateAxis j) f)⟫_ℂ=0 := by
  let T := actualJointSpectrum U S e he hp
  let A := (nativeActualLimitBlocks U S e he (B f)).out 2
  have hA (v : Hilbert U S e he) : T.cut R (A (T.cut 1 v))=A (T.cut 1 v) :=
    nativeTestColumn_outputCut U S e he hp B ha hs f 2 R (T.cut 1 v) hTransfer
  have hh (s : ℝ) : nativeTestColumn U S e he B ha hs 2 x (shift (s • coordinateAxis j) f) =
      T.U (s • coordinateAxis j) (A (T.U ((-s) • coordinateAxis j) x)) := by
    rw [nativeTestColumn_shifted_read U S e he hp B ha hs shift hCov,neg_smul]
  intro s
  rw [hh]
  exact actualSpatialMatrix_real_zero T j 1 R zero_le_one (by positivity) A x y hx hA δ hδ
    (fun t h1 h2 => by rw [← hh]; exact hzero t h1 h2) s
#print axioms XuGap.ActualUltraPreHilbert.nativeTestColumn_shifted_read
#print axioms XuGap.ActualUltraPreHilbert.nativeTestColumn_timePropagation
#print axioms XuGap.ActualUltraPreHilbert.nativeTestColumn_spatialPropagation
end ActualUltraPreHilbert
end XuGap
