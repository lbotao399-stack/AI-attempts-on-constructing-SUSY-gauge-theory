import XuGap.ActualOriginalSquareAverage
import XuGap.ActualNativeEffectTrueCut
import XuGap.ActualNativeSquareIntegrable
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


def actualOriginalEffectGraph :=
  actualFieldGraph (actualJointSpectrum U S e he hp).resolution.smooth
    (nativeFieldAct U S e he hp (actualOriginalNativeBlocks S e he F hF hFt) p hB)
    (nativeFieldAct U S e he hp (actualOriginalNativeBlocks S e he G hG hGt) q hD)
    (actualJointSpectrum U S e he hp).resolution.dense
    (nativeRapid_formal U S e he hp _ _ p q hB hD
      (originalNativeBlock_formal S e F G h))

theorem actualOriginal_effectTrueCut (m : ℕ) (C K c : ℝ) (hC0 : 0 ≤ C) (hK0 : 0 ≤ K)
    (hC : ∀ i v, ‖originalUncutColumn S e G (m+1) i v‖ ≤ C*‖v‖)
    (htail : ∀ (n i:ℕ), ‖originalBoundedColumn S e G (m+1) C hC i-
      S.cut (e i*n)*originalBoundedColumn S e G (m+1) C hC i‖ ≤ K/(1+(n:ℝ)))
    (μ : Measure FourMomentum) [IsProbabilityMeasure μ]
    (hOriginal : ∀ u : ActualUltraPreHilbert U S e he,
      (∀ i, S.cut (e i*(m+1:ℕ)) (u.seq.val i)=u.seq.val i) →
      ∀ᶠ i in (U : Filter ℕ),
      (∫ z, ‖originalUncutColumn S e G (m+1) i (S.U ((e i)⁻¹ • (-z)) (u.seq.val i))‖^2 ∂μ) ≤ c*‖u.seq.val i‖^2)
    (t : ℝ) (ht : 0 < t) (x : Hilbert U S e he) (hx : (actualJointSpectrum U S e he hp).cut m x=x) :
    let A := (actualOriginalEffectGraph U S e he hp F G h hF hFt hG hGt p q hB hD).effect t
    0 ≤ (actualSpatialQuadratic (actualJointSpectrum U S e he hp) A μ x).re ∧
      (actualSpatialQuadratic (actualJointSpectrum U S e he hp) A μ x).re ≤ (c/t^2)*‖x‖^2 := by
  let B := actualOriginalNativeBlocks S e he F hF hFt
  let D := actualOriginalNativeBlocks S e he G hG hGt
  let Q := originalBoundedColumn S e G (m+1) C hC
  have hAdj0 (l m i : ℕ) (x y : H) : ⟪B.data l m i x,y⟫_ℂ = ⟪x,D.data m l i y⟫_ℂ :=
    originalNativeBlock_formal S e F G h l m i x y
  have hAdj := nativeRapid_formal U S e he hp B D p q hB hD hAdj0
  have hNorm : ∀ i, ‖Q i‖≤ C := fun i => ContinuousLinearMap.opNorm_le_bound _ hC0 (hC i)
  let R := nativePositiveProduct S e (m+1) Q C hNorm (originalBoundedColumn_right S e G (m+1) C hC)
  have hK : ∀ (n i:ℕ), ‖S.read (auxSymbol (upperEnergyRamp n 0) (e i))*Q i-Q i‖ ≤
      (2*K)/(1+(n:ℝ)) := fun n i => originalPlateau_tail_bound S e hp (Q i) n i K (htail n i)
  have hTail : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ n i,
      ‖(nativePlateauProductBlock S e B D (m+1) n (m+1)).data i-R.data i‖ ≤ C'/(1+(n:ℝ)) := by
    refine ⟨C*(2*K),by positivity,fun n i => ?_⟩
    rw [originalNativePlateauProduct_exact S e he hp F G h hF hFt hG hGt (m+1) n i C hC]
    change ‖ContinuousLinearMap.adjoint (Q i) *
        (S.read (auxSymbol (upperEnergyRamp n 0) (e i))*Q i)-ContinuousLinearMap.adjoint (Q i)*Q i‖ ≤ _
    rw [← mul_sub]
    refine (norm_mul_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact (mul_le_mul (hNorm i) (hK n i) (norm_nonneg _) hC0).trans_eq (by ring)
  apply nativeEffect_trueCut_bound U S e he hp m _ _ hAdj t ht μ c _ x hx
  intro u hu
  refine ⟨actualNativeProductOrbit_integrable U S e he hp (m+1) u hu B D p q hB hD R hTail hAdj μ,?_⟩
  exact (actualOriginalSquareAverage U S e he hp F G h hF hFt hG hGt p q hB hD (m+1) u hu
    C K c hC0 hK0 hC htail μ (hOriginal u hu)).2
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalEffectGraph
#print axioms XuGap.ActualUltraPreHilbert.actualOriginal_effectTrueCut
end ActualUltraPreHilbert
end XuGap
