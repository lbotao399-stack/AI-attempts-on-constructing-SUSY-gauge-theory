import D4Bridge.RapidRows
import D4Bridge.MirrorTest
import D4Bridge.ColumnMatch

/-!
# One matrix identity controls both original fields

The adjoint field is specified on the shared smooth domain only. Its
identification on finite energy rectangles follows by testing the
adjoint pairing with cut vectors.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H)
    (e : ℕ → ℝ) (D : ℕ → ℕ → ℕ → H →L[ℂ] H)
    {C : ℝ} {p : ℕ} (he : ∀ i, 0 < e i) (hD : Raw S e D C p)

variable (f : SpaceTest) (F : ℕ → Module.End ℂ S.resolution.smooth)

def Identifies : Prop :=
  ∀ l m i v, originalNativeFieldBlock S e F l m i v = sample S e D f l m i v

variable (hF : Identifies S e D f F)

include he hF in
theorem identifies_adjoint (G : ℕ → Module.End ℂ S.resolution.smooth)
    (formal : ∀ (i : ℕ) (x y : S.resolution.smooth), ⟪(F i x:H),(y:H)⟫_ℂ = ⟪(x:H),(G i y:H)⟫_ℂ) :
    Identifies S e (opposite D) (conjugated f) G := by
  intro l m i v
  rw [← sample_adjoint S e D he f m l i]
  apply ext_inner_left ℂ
  intro u
  change _ = ⟪u,ContinuousLinearMap.adjoint (sample S e D f m l i) v⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right,← hF,
    originalNativeBlock_formal S e F G formal]

omit [CompleteSpace H] in
include hD hF in
theorem finite_size (l m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i v, ‖originalNativeFieldBlock S e F l m i v‖ ≤ A*‖v‖ := by
  obtain ⟨A,hA⟩ := sample_size S e D hD f l m
  refine ⟨A,(norm_nonneg _).trans (hA 0),fun i v => ?_⟩
  rw [hF]
  exact (sample S e D f l m i).le_of_opNorm_le (hA i) _

include he hD hF in
theorem finite_tail (m : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n k, N ≤ n → N ≤ k →
      ∀ i v, ‖originalNativeFieldBlock S e F n m i v-originalNativeFieldBlock S e F k m i v‖
        ≤ δ*‖v‖ := by
  obtain ⟨N,hN⟩ := sample_tail S e D he hD f m δ hδ
  refine ⟨N,fun n k hn hk i v => ?_⟩
  rw [hF,hF,← ContinuousLinearMap.sub_apply]
  exact ContinuousLinearMap.le_of_opNorm_le _ (hN n k hn hk i) _

theorem original_rows (he : ∀ i, 0 < e i) (hD : Raw S e D C p)
    (hF : Identifies S e D f F) (N : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ j k i,
      ‖nativeWindowData S e (actualOriginalNativeBlocks S e (fun i => (he i).le) F
          (finite_size S e D hD f F hF) (finite_tail S e D he hD f F hF)) j k i‖ ≤
        A*(1+(j:ℝ)+k)^p/(1+|(j:ℝ)-k|)^N := by
  have eq : (actualOriginalNativeBlocks S e (fun i => (he i).le) F
          (finite_size S e D hD f F hF) (finite_tail S e D he hD f F hF)).data =
        (blocks S e D he hD f).data := by
    funext l m i
    exact ContinuousLinearMap.ext (hF l m i)
  unfold nativeWindowData
  rw [eq]
  exact rapid_rows S e D he hD f N

#print axioms XuGap.NativeSchwartz.Identifies
#print axioms XuGap.NativeSchwartz.identifies_adjoint
#print axioms XuGap.NativeSchwartz.finite_size
#print axioms XuGap.NativeSchwartz.finite_tail
#print axioms XuGap.NativeSchwartz.original_rows
end XuGap.NativeSchwartz
