import XuGap.ActualFiniteBandUltralimitNativeWindow
import XuGap.ActualFiniteBandUltralimitEventualBound
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (B : NativeCutBlocks S e)
theorem nativeLimitWindow_eventual_cost (j k : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hlim : ∀ᶠ i in (U : Filter ℕ), ‖nativeWindowData S e B j k i‖ ≤ C) :
    ‖nativeLimitWindow U S e he B j k‖ ≤ C := by
  let K := nativeBlockBound S e B (j+2) (k+2)+
    nativeBlockBound S e B j (k+2)+nativeBlockBound S e B (j+2) k+
    nativeBlockBound S e B j k
  have hb (l m : ℕ) : 0 ≤ nativeBlockBound S e B l m :=
    (norm_nonneg (B.data l m 0)).trans (nativeBlock_bound S e B l m 0)
  have hK (i : ℕ) : ‖nativeWindowData S e B j k i‖ ≤ K := by
    unfold K nativeWindowData
    by_cases hj : j=0 <;> by_cases hk : k=0 <;>
      simp only [hj,hk,or_true,or_false,if_true,if_false,sub_zero,add_zero]
    · nlinarith [nativeBlock_bound S e B (0+2) (0+2) i,hb 0 (0+2),hb (0+2) 0,hb 0 0]
    · have h := (norm_sub_le _ _).trans (add_le_add
        (nativeBlock_bound S e B (0+2) (k+2) i) (nativeBlock_bound S e B (0+2) k i))
      nlinarith [hb 0 (k+2),hb 0 k]
    · have h := (norm_sub_le _ _).trans (add_le_add
        (nativeBlock_bound S e B (j+2) (0+2) i) (nativeBlock_bound S e B j (0+2) i))
      nlinarith [hb (j+2) 0,hb j 0]
    · refine (norm_add_le _ _).trans (add_le_add ?_ (nativeBlock_bound S e B j k i))
      refine (norm_sub_le _ _).trans (add_le_add ?_ (nativeBlock_bound S e B (j+2) k i))
      exact (norm_sub_le _ _).trans (add_le_add
        (nativeBlock_bound S e B (j+2) (k+2) i) (nativeBlock_bound S e B j (k+2) i))
  let F := mapHilbert U S e he (nativeWindowData S e B j k) K hK
    (nativeWindow_band S e B he j k)
  have hEq : nativeLimitWindow U S e he B j k = F := by
    apply hilbert_ext_embed
    intro u
    unfold nativeLimitWindow nativeLimitBlock F
    by_cases hj : j=0 <;> by_cases hk : k=0 <;>
      simp only [hj,hk,or_true,or_false,if_true,if_false,ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.add_apply,ContinuousLinearMap.zero_apply,sub_zero,add_zero,
        mapHilbert_embed,← map_sub,← map_add]
    all_goals
      congr 1
      apply (equiv U S e he).injective
      apply Subtype.ext
      funext i
      simp [equiv,mapPoint,nativeWindowData,hj,hk]
      all_goals rfl
  rw [hEq]
  exact ContinuousLinearMap.opNorm_le_bound _ hC
    (mapHilbert_eventual_bound U S e he _ K hK (nativeWindow_band S e B he j k) C hC hlim)

#print axioms XuGap.ActualUltraPreHilbert.nativeLimitWindow_eventual_cost
end ActualUltraPreHilbert
end XuGap
