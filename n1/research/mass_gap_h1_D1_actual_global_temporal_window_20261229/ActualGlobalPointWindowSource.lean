import XuGap.ActualPaddedWindowFrequencyCutZero
import XuGap.ActualGlobalPointBlocks
import XuGap.ActualFiniteBandUltralimitNativeWindow
noncomputable section
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace SchwartzMap FourierTransform
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S:JointSpectrum H) (e:ℕ→ℝ) (he:∀ n,0<e n)
include he in
theorem actualNativeWindow_eq_energyWindow (B:NativeCutBlocks S e) (j k i:ℕ):
    nativeWindowData S e B j k i =
      actualEnergyWindow S (e i) j*B.data (j+2) (k+2) i*actualEnergyWindow S (e i) k:=by
  let P (l:ℕ):H→L[ℂ]H:=S.cut (e i*(l:ℝ))
  have hE (l:ℕ):actualEnergyWindow S (e i) l=P (l+2)-(if l=0 then 0 else P l):=by
    rw [actualEnergyWindow_eq S (e i) (he i).le l]
    simp only [P,Nat.cast_add,Nat.cast_ofNat]
  have h1:P (j+2)*B.data (j+2) (k+2) i*P (k+2)=B.data (j+2) (k+2) i:=by
    dsimp only [P]
    rw [B.left,B.right _ le_rfl]
  have h2:P j*B.data (j+2) (k+2) i*P (k+2)=B.data j (k+2) i:=by
    dsimp only [P]
    rw [B.left_nest (Nat.le_add_right j 2),B.right _ le_rfl]
  have h3:P (j+2)*B.data (j+2) (k+2) i*P k=B.data (j+2) k i:=by
    dsimp only [P]
    rw [B.left,B.right _ (Nat.le_add_right k 2)]
  have h4:P j*B.data (j+2) (k+2) i*P k=B.data j k i:=by
    dsimp only [P]
    rw [B.left_nest (Nat.le_add_right j 2),B.right _ (Nat.le_add_right k 2)]
  rw [hE j,hE k]
  unfold nativeWindowData
  by_cases hj:j=0 <;> by_cases hk:k=0
  · simp only [if_pos hj,if_pos hk,if_pos (Or.inl hj),sub_zero,add_zero,h1]
  · simp only [if_pos hj,if_neg hk,if_pos (Or.inl hj),sub_zero,add_zero,mul_sub,h1,h3]
  · simp only [if_neg hj,if_pos hk,if_pos (Or.inr hk),sub_zero,add_zero,sub_mul,h1,h2]
  · simp only [if_neg hj,if_neg hk,if_neg (not_or.mpr ⟨hj,hk⟩),sub_mul,mul_sub,h1,h2,h3,h4]
    abel
variable [CompleteSpace H] {ι L:Type*} [Group L] [TopologicalSpace L]
 (X:ContinuumSector S L ι) (a:ℕ→ℂ) (i:ι)
 (d:ℕ) {C:ℝ} (hC:0≤C)
 (h:∀ n j k:ℕ,‖a n • physicalPoint (X.fields.form i) (e n*(2+(j:ℝ)+k)) 0‖≤C*(1+(j:ℝ)+k)^d)
include hC h in
theorem actualGlobalPointWindow_integral (f:SpaceTest) (j k n:ℕ):
    nativeWindowData S e (actualGlobalPointBlocks X e he a i f d hC h) j k n =
      ∫ x,f x • (actualWindowWave S (e n) j x*
        (a n • physicalPoint (X.fields.form i) (e n*(2+(j:ℝ)+k)) 0)*
         actualWindowWave S (e n) k (-x)):=by
  rw [actualNativeWindow_eq_energyWindow S e he]
  change actualEnergyWindow S (e n) j*actualGlobalPointBlock X e a i f (j+2) (k+2) n*
    actualEnergyWindow S (e n) k=_
  unfold actualGlobalPointBlock
  apply actualPointCutWindow_integral
  · exact he n
  · exact mul_nonneg (he n).le (by positivity)
  · push_cast; exact le_rfl
  · push_cast; exact le_rfl
  · apply mul_le_mul_of_nonneg_left _ (he n).le
    push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]
  · apply mul_le_mul_of_nonneg_left _ (he n).le
    push_cast; linarith [Nat.cast_nonneg (α:=ℝ) j]
include hC h in
theorem actualGlobalPointWindow_high (f:SpaceTest) (K:Set ℝ) (hK:IsCompact K)
    (hf:Function.support (𝓕 ⇑f)⊆actualTimeProjection ⁻¹' K):
    ∃ J:ℕ,∀ j≥J+1,∀ n,nativeWindowData S e (actualGlobalPointBlocks X e he a i f d hC h) j 0 n=0:=by
  obtain ⟨m,hm⟩:=actualFrequencyRange_of_compact_support f K hK hf
  obtain ⟨J,hJ⟩:=actualPaddedWindowFrequencyCutZero S m
  exact ⟨J,fun j hj n=>by
    rw [actualGlobalPointWindow_integral S e he X a i d hC h]
    exact hJ j hj (e n) (he n) _ f hm⟩
include hC h in
theorem actualGlobalPointWindow_rows (f:SpaceTest) (N:ℕ):
    ∀ j k n,‖nativeWindowData S e (actualGlobalPointBlocks X e he a i f d hC h) j k n‖≤
      (9^N*weightIntegral (volume:Measure Momentum)*blockTest volume (axis 0) N f*C)*
        (1+(j:ℝ)+k)^d/(1+|(j:ℝ)-k|)^N:=by
  intro j k n
  rw [actualGlobalPointWindow_integral S e he X a i d hC h]
  apply (le_div_iff₀ (by positivity)).2
  rw [mul_comm]
  exact (actualWindowWave_schwartz S (e n) (he n) j k _ f N).trans
    ((mul_le_mul_of_nonneg_left (h n j k) (by
      have hTest:0≤blockTest volume (axis 0) N f:=by
        unfold blockTest;exact add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
      have hW:=weightIntegral_nonneg (volume:Measure Momentum)
      positivity)).trans_eq (by ring))
include hC h in
theorem actualGlobalPointWindow_cost :
    ∃ (P:SpaceTest→ℝ),Continuous P ∧ P 0=0 ∧ (∀ f,0≤P f) ∧
      ∀ f j n,‖nativeWindowData S e (actualGlobalPointBlocks X e he a i f d hC h) j 0 n‖≤
        P f*(1/(1+(j:ℝ))^2):=by
  let P (f:SpaceTest):ℝ:=9^(d+2)*weightIntegral (volume:Measure Momentum)*blockTest volume (axis 0) (d+2) f*C
  refine ⟨P,((continuous_const.mul (blockTest_continuous volume (axis 0) (d+2))).mul continuous_const),by simp [P],
    fun f=>by
      have hTest:0≤blockTest volume (axis 0) (d+2) f:=by
        unfold blockTest;exact add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
      have hW:=weightIntegral_nonneg (volume:Measure Momentum)
      unfold P;positivity,?_⟩
  intro f j n
  refine (actualGlobalPointWindow_rows S e he X a i d hC h f (d+2) j 0 n).trans_eq ?_
  dsimp only [P]
  simp only [Nat.cast_zero,add_zero,sub_zero,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j)]
  rw [pow_add]
  field_simp
  ring
#print axioms XuGap.ActualUltraPreHilbert.actualNativeWindow_eq_energyWindow
#print axioms XuGap.ActualUltraPreHilbert.actualGlobalPointWindow_integral
#print axioms XuGap.ActualUltraPreHilbert.actualGlobalPointWindow_high
#print axioms XuGap.ActualUltraPreHilbert.actualGlobalPointWindow_rows
#print axioms XuGap.ActualUltraPreHilbert.actualGlobalPointWindow_cost
end ActualUltraPreHilbert
end XuGap
