import XuGap.ActualNativeTestPropagation
import XuGap.ActualDirectionUniqueness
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
theorem nativeTestColumn_directionPropagation (f : V) (j : FourMomentum) (R : ℕ) (x y : Hilbert U S e he)
    (hx : (actualJointSpectrum U S e he hp).cut 1 x=x)
    (hTransfer : ∀ l i, S.cut (e i*R)*(B f).data l 2 i=(B f).data l 2 i)
    (δ : ℝ) (hδ : 0<δ)
    (hzero : ∀ s : ℝ, -δ<s → s<δ →
      ⟪y,nativeTestColumn U S e he B ha hs 2 x (shift (s • j) f)⟫_ℂ=0) :
    ∀ s : ℝ, ⟪y,nativeTestColumn U S e he B ha hs 2 x (shift (s • j) f)⟫_ℂ=0 := by
  let T := actualJointSpectrum U S e he hp
  let A := (nativeActualLimitBlocks U S e he (B f)).out 2
  have hA (v : Hilbert U S e he) : T.cut R (A (T.cut 1 v))=A (T.cut 1 v) :=
    nativeTestColumn_outputCut U S e he hp B ha hs f 2 R (T.cut 1 v) hTransfer
  have hh (s : ℝ) : nativeTestColumn U S e he B ha hs 2 x (shift (s • j) f) =
      T.U (s • j) (A (T.U ((-s) • j) x)) := by
    rw [nativeTestColumn_shifted_read U S e he hp B ha hs shift hCov,neg_smul]
  intro s
  rw [hh]
  exact actualDirectionMatrix_real_zero T j 1 R zero_le_one (by positivity) A x y hx hA δ hδ
    (fun t h1 h2 => by rw [← hh]; exact hzero t h1 h2) s

#print axioms XuGap.ActualUltraPreHilbert.nativeTestColumn_directionPropagation
end ActualUltraPreHilbert
end XuGap
