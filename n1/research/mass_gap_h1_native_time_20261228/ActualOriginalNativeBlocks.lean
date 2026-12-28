import XuGap.ActualFiniteBandUltralimitNativeCutBlocks
import XuGap.SpectralEnergy
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)

def originalSmoothCut (r : ℝ) : H →ₗ[ℂ] S.resolution.smooth where
  toFun x := ⟨S.cut r x,S.cut_smooth r x⟩
  map_add' _x _y := Subtype.ext (map_add _ _ _)
  map_smul' _c _x := Subtype.ext (map_smul _ _ _)

def originalNativeFieldBlock (F : ℕ → Module.End ℂ S.resolution.smooth) (l m i : ℕ) : H →ₗ[ℂ] H :=
  (S.cut (e i*l)).toLinearMap.comp (S.resolution.smooth.subtype.comp
    ((F i).comp (originalSmoothCut S (e i*m))))

include he in
def actualOriginalNativeBlocks (F : ℕ → Module.End ℂ S.resolution.smooth)
    (hsize : ∀ l m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i v, ‖originalNativeFieldBlock S e F l m i v‖ ≤ C*‖v‖)
    (htail : ∀ (m : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ, ∀ n k, N ≤ n → N ≤ k →
      ∀ i v, ‖originalNativeFieldBlock S e F n m i v-originalNativeFieldBlock S e F k m i v‖ ≤ δ*‖v‖) :
    NativeCutBlocks S e where
  data l m i := (originalNativeFieldBlock S e F l m i).mkContinuous
    (Classical.choose (hsize l m)) ((Classical.choose_spec (hsize l m)).2 i)
  size l m := ⟨Classical.choose (hsize l m),fun i =>
    ContinuousLinearMap.opNorm_le_bound _ (Classical.choose_spec (hsize l m)).1
      ((Classical.choose_spec (hsize l m)).2 i)⟩
  left l m i := by
    ext v
    change S.cut (e i*l) (S.cut (e i*l) (F i (originalSmoothCut S (e i*m) v))) =
      S.cut (e i*l) (F i (originalSmoothCut S (e i*m) v))
    rw [← ContinuousLinearMap.mul_apply,S.nested (le_rfl : e i*(l:ℝ) ≤ e i*l)]
  left_nest {l n} h m i := by
    ext v
    change S.cut (e i*l) (S.cut (e i*n) (F i (originalSmoothCut S (e i*m) v))) =
      S.cut (e i*l) (F i (originalSmoothCut S (e i*m) v))
    have hh : e i*(l:ℝ) ≤ e i*(n:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast h) (he i)
    rw [← ContinuousLinearMap.mul_apply,S.nested hh]
  right l {m k} h i := by
    ext v
    change S.cut (e i*l) (F i (originalSmoothCut S (e i*k) (S.cut (e i*m) v))) =
      S.cut (e i*l) (F i (originalSmoothCut S (e i*m) v))
    have h' : originalSmoothCut S (e i*k) (S.cut (e i*m) v) =
        originalSmoothCut S (e i*m) v := by
      apply Subtype.ext
      change S.cut (e i*k) (S.cut (e i*m) v) = S.cut (e i*m) v
      have hh : e i*(m:ℝ) ≤ e i*(k:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast h) (he i)
      rw [← ContinuousLinearMap.mul_apply,S.nested_reverse_actual hh]
    rw [h']
  tail m δ hδ := by
    obtain ⟨N,hN⟩ := htail m δ hδ
    exact ⟨N,fun n k hn hk i => ContinuousLinearMap.opNorm_le_bound _ hδ.le
      (hN n k hn hk i)⟩

theorem actualOriginalNativeBlocks_apply (F : ℕ → Module.End ℂ S.resolution.smooth)
    (hsize : ∀ l m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i v, ‖originalNativeFieldBlock S e F l m i v‖ ≤ C*‖v‖)
    (htail : ∀ (m : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ, ∀ n k, N ≤ n → N ≤ k →
      ∀ i v, ‖originalNativeFieldBlock S e F n m i v-originalNativeFieldBlock S e F k m i v‖ ≤ δ*‖v‖)
    (l m i : ℕ) (v : H) :
    (actualOriginalNativeBlocks S e he F hsize htail).data l m i v =
      S.cut (e i*l) (F i (originalSmoothCut S (e i*m) v)) := rfl

#print axioms XuGap.ActualUltraPreHilbert.actualOriginalNativeBlocks
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalNativeBlocks_apply
end ActualUltraPreHilbert
end XuGap
