import XuGap.ActualOriginalEffectTrueCut
import XuGap.ActualBroadWeightEq15
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (hp : ∀ i, 0 < e i)
variable (F G : ℕ → Module.End ℂ S.resolution.smooth)
    (h : ∀ (i : ℕ) (x y : S.resolution.smooth), ⟪(F i x:H),(y:H)⟫_ℂ = ⟪(x:H),(G i y:H)⟫_ℂ)
    (hF : ∀ l m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i v, ‖originalNativeFieldBlock S e F l m i v‖ ≤ C*‖v‖)
    (hFt : ∀ (m : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ, ∀ n k, N ≤ n → N ≤ k →
      ∀ i v, ‖originalNativeFieldBlock S e F n m i v-originalNativeFieldBlock S e F k m i v‖ ≤ δ*‖v‖)
    (hG : ∀ l m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i v, ‖originalNativeFieldBlock S e G l m i v‖ ≤ C*‖v‖)
    (hGt : ∀ (m : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ, ∀ n k, N ≤ n → N ≤ k →
      ∀ i v, ‖originalNativeFieldBlock S e G n m i v-originalNativeFieldBlock S e G k m i v‖ ≤ δ*‖v‖)
    (p q : ℕ)
    (hB : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e (actualOriginalNativeBlocks S e he F hF hFt) j k i‖ ≤ C*(1+(j:ℝ)+k)^p/(1+|(j:ℝ)-k|)^N)
    (hD : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e (actualOriginalNativeBlocks S e he G hG hGt) j k i‖ ≤ C*(1+(j:ℝ)+k)^q/(1+|(j:ℝ)-k|)^N)



theorem actualOriginal_effectShapeEq15 (m : ℕ) (C K c : ℝ) (hC0 : 0 ≤ C) (hK0 : 0 ≤ K) (hc0 : 0 ≤ c)
    (hC : ∀ i v, ‖originalUncutColumn S e G (m+1) i v‖ ≤ C*‖v‖)
    (htail : ∀ (n i:ℕ), ‖originalBoundedColumn S e G (m+1) C hC i-
      S.cut (e i*n)*originalBoundedColumn S e G (m+1) C hC i‖ ≤ K/(1+(n:ℝ)))
    (hShape : Momentum → ℝ) (hPos : ∀ x, 0 ≤ hShape x) (hCont : Continuous hShape)
    (hInt : Integrable hShape) (hMass : (∫ x,hShape x)=1)
    (r t : ℝ) (ht : 0 < t)
    (hOriginal : ∀ τ : ℝ, 0 < τ → ∀ u : ActualUltraPreHilbert U S e he,
      (∀ i, S.cut (e i*(m+1:ℕ)) (u.seq.val i)=u.seq.val i) →
      ∀ᶠ i in (U : Filter ℕ),
      (∫ z, ‖originalUncutColumn S e G (m+1) i (S.U ((e i)⁻¹ • (-z)) (u.seq.val i))‖^2
        ∂actualProfileMeasure hShape τ r) ≤ (c*Real.sqrt τ)*‖u.seq.val i‖^2) :
    let T := actualJointSpectrum U S e he hp
    let A := (actualOriginalEffectGraph U S e he hp F G h hF hFt hG hGt p q hB hD).effect t
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ τ : ℝ, 0 < τ → ∀ v : Hilbert U S e he, T.cut m v=v →
      (actualSpatialQuadratic T A (actualProfileMeasure hShape τ r) v).re ≤ C'*Real.sqrt τ*‖v‖^2 := by
  refine ⟨c/t^2,by positivity,?_⟩
  intro τ hτ v hv
  let μ := actualProfileMeasure hShape τ r
  letI : IsProbabilityMeasure μ := actualProfileMeasure_prob hShape hPos hCont hInt hMass τ r
  have hh := (actualOriginal_effectTrueCut U S e he hp F G h hF hFt hG hGt p q hB hD m C K
    (c*Real.sqrt τ) hC0 hK0 hC htail μ (hOriginal τ hτ) t ht v hv).2
  refine hh.trans_eq ?_
  ring

theorem actualOriginal_effectBroadEq15 (m : ℕ) (C K c : ℝ) (hC0 : 0 ≤ C) (hK0 : 0 ≤ K) (hc0 : 0 ≤ c)
    (hC : ∀ i v, ‖originalUncutColumn S e G (m+1) i v‖ ≤ C*‖v‖)
    (htail : ∀ (n i:ℕ), ‖originalBoundedColumn S e G (m+1) C hC i-
      S.cut (e i*n)*originalBoundedColumn S e G (m+1) C hC i‖ ≤ K/(1+(n:ℝ)))
    (hShape : Momentum → ℝ) (hPos : ∀ x, 0 ≤ hShape x) (hCont : Continuous hShape)
    (hInt : Integrable hShape) (hMass : (∫ x,hShape x)=1)
    (r t : ℝ) (ht : 0 < t)
    (hOriginal : ∀ τ : ℝ, 0 < τ → ∀ u : ActualUltraPreHilbert U S e he,
      (∀ i, S.cut (e i*(m+1:ℕ)) (u.seq.val i)=u.seq.val i) →
      ∀ᶠ i in (U : Filter ℕ),
      (∫ z, ‖originalUncutColumn S e G (m+1) i (S.U ((e i)⁻¹ • (-z)) (u.seq.val i))‖^2
        ∂actualProfileMeasure hShape τ r) ≤ (c*Real.sqrt τ)*‖u.seq.val i‖^2) :
    let T := actualJointSpectrum U S e he hp
    let A := (actualOriginalEffectGraph U S e he hp F G h hF hFt hG hGt p q hB hD).effect t
    ∀ n : ℕ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ τ : ℝ, 0 < τ → ∀ v : Hilbert U S e he, T.cut m v=v →
      (∫ x,actualBroadWeight hShape n x*(actualSpatialMatrix T A v (splitPosition (r • shellShift τ x))).re)
      ≤ C'*Real.sqrt τ*‖v‖^2 := by
  apply actualBroadWeight_fromEq15 _ hShape hPos hCont hInt m r _
  exact actualOriginal_effectShapeEq15 U S e he hp F G h hF hFt hG hGt p q hB hD m C K c hC0 hK0 hc0
    hC htail hShape hPos hCont hInt hMass r t ht hOriginal
#print axioms XuGap.ActualUltraPreHilbert.actualOriginal_effectShapeEq15
#print axioms XuGap.ActualUltraPreHilbert.actualOriginal_effectBroadEq15
end ActualUltraPreHilbert
end XuGap
