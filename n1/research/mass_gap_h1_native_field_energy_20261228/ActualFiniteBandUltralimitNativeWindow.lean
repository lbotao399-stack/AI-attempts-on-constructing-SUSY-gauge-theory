import XuGap.ActualFiniteBandUltralimitNativeCutBlocks

noncomputable section
namespace XuGap
section NativeBlocks
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace ActualUltraPreHilbert
variable (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
variable (B : NativeCutBlocks S e)

def nativeWindowData (j k i : ℕ) : H →L[ℂ] H :=
  B.data (j+2) (k+2) i -
    (if j=0 then 0 else B.data j (k+2) i) -
    (if k=0 then 0 else B.data (j+2) k i) +
    (if j=0 ∨ k=0 then 0 else B.data j k i)

def nativeLimitWindow (j k : ℕ) : Hilbert U S e he →L[ℂ] Hilbert U S e he :=
  nativeLimitBlock U S e he B (j+2) (k+2) -
    (if j=0 then 0 else nativeLimitBlock U S e he B j (k+2)) -
    (if k=0 then 0 else nativeLimitBlock U S e he B (j+2) k) +
    (if j=0 ∨ k=0 then 0 else nativeLimitBlock U S e he B j k)

theorem nativeWindow_band (hNonneg : ∀ i, 0 ≤ e i) (j k : ℕ) (L : ℝ) (_ : 0 ≤ L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i v, S.cut (e i*L) v = v →
      S.cut (e i*M) (nativeWindowData S e B j k i v) = nativeWindowData S e B j k i v := by
  refine ⟨((j+2:ℕ):ℝ),Nat.cast_nonneg _,fun i v _ => ?_⟩
  have h (m : ℕ) : S.cut (e i*((j+2:ℕ):ℝ))*B.data j m i = B.data j m i := by
    have hle : e i*(j:ℝ) ≤ e i*((j+2:ℕ):ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right j 2) (hNonneg i)
    rw [← B.left j m i,← mul_assoc,S.nested_reverse_actual hle,B.left j m i]
  have h1 := DFunLike.congr_fun (B.left (j+2) (k+2) i) v
  have h2 := DFunLike.congr_fun (B.left (j+2) k i) v
  have h3 := DFunLike.congr_fun (h (k+2)) v
  have h4 := DFunLike.congr_fun (h k) v
  change S.cut (e i*((j+2:ℕ):ℝ)) (B.data (j+2) (k+2) i v) = _ at h1
  change S.cut (e i*((j+2:ℕ):ℝ)) (B.data (j+2) k i v) = _ at h2
  change S.cut (e i*((j+2:ℕ):ℝ)) (B.data j (k+2) i v) = _ at h3
  change S.cut (e i*((j+2:ℕ):ℝ)) (B.data j k i v) = _ at h4
  by_cases hj : j=0 <;> by_cases hk : k=0 <;>
    (try simp only [hj,hk] at h1 h2 h3 h4) <;>
    simp only [nativeWindowData,hj,hk,or_true,or_false,if_true,if_false,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.zero_apply,
      sub_zero,add_zero,map_sub,map_add,h1,h2,h3,h4]

theorem nativeLimitWindow_cost (j k : ℕ) (C : ℝ)
    (hC : ∀ i, ‖nativeWindowData S e B j k i‖ ≤ C) :
    ‖nativeLimitWindow U S e he B j k‖ ≤ C := by
  let F := mapHilbert U S e he (nativeWindowData S e B j k) C hC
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
  exact ContinuousLinearMap.opNorm_le_bound _
    ((norm_nonneg (nativeWindowData S e B j k 0)).trans (hC 0))
    (mapHilbert_bound U S e he _ C hC (nativeWindow_band S e B he j k))
#print axioms XuGap.ActualUltraPreHilbert.nativeWindow_band
#print axioms XuGap.ActualUltraPreHilbert.nativeLimitWindow_cost
end ActualUltraPreHilbert
end NativeBlocks
end XuGap
