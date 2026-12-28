import XuGap.ActualOriginalPlateauExact
import XuGap.ActualNativeSquareAverage
import XuGap.ActualNativeFormalAdjoint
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

include F h hF hFt p hB in
theorem actualOriginalSquareAverage (m : ℕ) (u : ActualUltraPreHilbert U S e he)
    (hu : ∀ i, S.cut (e i*m) (u.seq.val i)=u.seq.val i)
    (C K c : ℝ) (hC0 : 0 ≤ C) (hK0 : 0 ≤ K)
    (hC : ∀ i v, ‖originalUncutColumn S e G m i v‖ ≤ C*‖v‖)
    (htail : ∀ (n i:ℕ), ‖originalBoundedColumn S e G m C hC i-
      S.cut (e i*n)*originalBoundedColumn S e G m C hC i‖ ≤ K/(1+(n:ℝ)))
    (μ : Measure FourMomentum) [IsProbabilityMeasure μ]
    (hOriginal : ∀ᶠ i in (U : Filter ℕ),
      (∫ z, ‖originalUncutColumn S e G m i (S.U ((e i)⁻¹ • (-z)) (u.seq.val i))‖^2 ∂μ) ≤ c*‖u.seq.val i‖^2) :
    0 ≤ (∫ z, ‖nativeFieldAct U S e he hp (actualOriginalNativeBlocks S e he G hG hGt)
      q hD (nativeOrbitSmooth U S e he hp m u hu (-z))‖^2 ∂μ) ∧
    (∫ z, ‖nativeFieldAct U S e he hp (actualOriginalNativeBlocks S e he G hG hGt)
      q hD (nativeOrbitSmooth U S e he hp m u hu (-z))‖^2 ∂μ) ≤ c*‖embed U S e he u‖^2 := by
  let B := actualOriginalNativeBlocks S e he F hF hFt
  let D := actualOriginalNativeBlocks S e he G hG hGt
  let Q := originalBoundedColumn S e G m C hC
  have hAdj0 (l m i : ℕ) (x y : H) : ⟪B.data l m i x,y⟫_ℂ = ⟪x,D.data m l i y⟫_ℂ :=
    originalNativeBlock_formal S e F G h l m i x y
  have hAdj := nativeRapid_formal U S e he hp B D p q hB hD hAdj0
  have hK : ∀ (n i:ℕ), ‖S.read (auxSymbol (upperEnergyRamp n 0) (e i))*Q i-Q i‖ ≤
      (2*K)/(1+(n:ℝ)) := fun n i => originalPlateau_tail_bound S e hp (Q i) n i K (htail n i)
  have hNorm : ∀ i, ‖Q i‖ ≤ C := fun i =>
    ContinuousLinearMap.opNorm_le_bound _ hC0 (hC i)
  exact actualNativeSquareAverage U S e he hp m u hu B D p q hB hD Q C (2*K) c hC0
    (by positivity) hNorm (originalBoundedColumn_right S e G m C hC)
    (fun n i => originalNativePlateauProduct_exact S e he hp F G h hF hFt hG hGt m n i C hC)
    hK hAdj μ hOriginal

#print axioms XuGap.ActualUltraPreHilbert.actualOriginalSquareAverage
end ActualUltraPreHilbert
end XuGap
