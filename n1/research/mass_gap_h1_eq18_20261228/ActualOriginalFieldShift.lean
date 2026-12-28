import XuGap.ActualNativeTranslationField
import XuGap.ActualOriginalNativeBlocks
noncomputable section
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (hp : ∀ i, 0 < e i)
variable (z : FourMomentum) (F F' : ℕ → Module.End ℂ S.resolution.smooth)
    (h : ∀ i (x : S.resolution.smooth),
      (F' i ⟨S.U ((e i)⁻¹ • z) x,S.U_smooth _ x.property⟩:H) =
        S.U ((e i)⁻¹ • z) (F i x:H))
    (hF : ∀ l m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i v, ‖originalNativeFieldBlock S e F l m i v‖ ≤ C*‖v‖)
    (hFt : ∀ (m : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ, ∀ n k, N ≤ n → N ≤ k →
      ∀ i v, ‖originalNativeFieldBlock S e F n m i v-originalNativeFieldBlock S e F k m i v‖ ≤ δ*‖v‖)
    (hF' : ∀ l m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i v, ‖originalNativeFieldBlock S e F' l m i v‖ ≤ C*‖v‖)
    (hFt' : ∀ (m : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ, ∀ n k, N ≤ n → N ≤ k →
      ∀ i v, ‖originalNativeFieldBlock S e F' n m i v-originalNativeFieldBlock S e F' k m i v‖ ≤ δ*‖v‖)

include h in
theorem originalNativeFieldBlock_shift (l m i : ℕ) :
    (actualOriginalNativeBlocks S e he F' hF' hFt').data l m i * S.U ((e i)⁻¹ • z) =
      S.U ((e i)⁻¹ • z) * (actualOriginalNativeBlocks S e he F hF hFt).data l m i := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.mul_apply,actualOriginalNativeBlocks_apply]
  have heq : originalSmoothCut S (e i*m) (S.U ((e i)⁻¹ • z) x) =
      ⟨S.U ((e i)⁻¹ • z) (originalSmoothCut S (e i*m) x),
        S.U_smooth _ (originalSmoothCut S (e i*m) x).property⟩ := by
    apply Subtype.ext
    change S.cut (e i*m) (S.U ((e i)⁻¹ • z) x)=S.U ((e i)⁻¹ • z) (S.cut (e i*m) x)
    exact DFunLike.congr_fun (S.U_cut ((e i)⁻¹ • z) (e i*m)).eq.symm x
  rw [heq,h]
  exact DFunLike.congr_fun (S.U_cut ((e i)⁻¹ • z) (e i*l)).eq.symm _

variable (p q : ℕ)
    (hB : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e (actualOriginalNativeBlocks S e he F hF hFt) j k i‖ ≤ C*(1+(j:ℝ)+k)^p/(1+|(j:ℝ)-k|)^N)
    (hB' : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e (actualOriginalNativeBlocks S e he F' hF' hFt') j k i‖ ≤ C*(1+(j:ℝ)+k)^q/(1+|(j:ℝ)-k|)^N)
include h in
theorem actualOriginalField_shift (x : (actualJointSpectrum U S e he hp).resolution.smooth) :
    (nativeActualRapidMapFromWindows U S e he (actualOriginalNativeBlocks S e he F' hF' hFt') hp q hB').value
      (actualJointSpectrum U S e he hp).resolution (nativeTranslatedCore U S e he hp z x) =
      (actualJointSpectrum U S e he hp).U z
        ((nativeActualRapidMapFromWindows U S e he (actualOriginalNativeBlocks S e he F hF hFt) hp p hB).value
          (actualJointSpectrum U S e he hp).resolution x) :=
  nativeRapid_translation U S e he hp _ _ p q hB hB' z
    (originalNativeFieldBlock_shift S e he z F F' h hF hFt hF' hFt') x

#print axioms XuGap.ActualUltraPreHilbert.originalNativeFieldBlock_shift
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalField_shift
end ActualUltraPreHilbert
end XuGap
