import XuGap.OriginalNativeCommonLiftFrame944

namespace XuGap
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2)
noncomputable section

theorem originalCrossFrameSample944 {ι:Type} (r s i j:ι) (g h k:ι→SU2) (P:SU2):
    originalFrameChange944 r g h i*(g i*P*(g j)⁻¹)*(originalFrameChange944 s g k j)⁻¹ =
      g r*(h i*P*(k j)⁻¹)*(g s)⁻¹:=by
  unfold originalFrameChange944
  group

def originalNativePredictorCost944 {ι:Type} [Fintype ι]
    (w:ι→ℝ) (X:ι→SU2) (Q:SU2):ℝ:=
  ∑ i,w i*originalNativeBondPrice944 (X i*Q⁻¹)

theorem originalPredictorCostCov944 {ι:Type} [Fintype ι]
    (w:ι→ℝ) (X:ι→SU2) (Q a b:SU2):
    originalNativePredictorCost944 w (fun i=>a*X i*b⁻¹) (a*Q*b⁻¹)=
      originalNativePredictorCost944 w X Q:=by
  unfold originalNativePredictorCost944
  apply Finset.sum_congr rfl
  intro i _
  have he:(a*X i*b⁻¹)*(a*Q*b⁻¹)⁻¹=a*(X i*Q⁻¹)*a⁻¹:=by group
  rw [he,originalNativeBondPriceConj944]

theorem originalPredictorMinimumCov944 {ι:Type} [Fintype ι]
    (w:ι→ℝ) (X:ι→SU2) (Q a b:SU2)
    (hm:∀ R,originalNativePredictorCost944 w X Q≤originalNativePredictorCost944 w X R)
    (hu:∀ R,originalNativePredictorCost944 w X R=originalNativePredictorCost944 w X Q→R=Q):
    let X':=fun i=>a*X i*b⁻¹
    let Q':=a*Q*b⁻¹
    (∀ R,originalNativePredictorCost944 w X' Q'≤originalNativePredictorCost944 w X' R)∧
    (∀ R,originalNativePredictorCost944 w X' R=originalNativePredictorCost944 w X' Q'→R=Q'):=by
  dsimp only
  refine ⟨?_,?_⟩
  · intro R
    have hR:a*(a⁻¹*R*b)*b⁻¹=R:=by group
    have hh:=originalPredictorCostCov944 w X (a⁻¹*R*b) a b
    rw [hR] at hh
    rw [originalPredictorCostCov944,hh]
    exact hm _
  · intro R e
    have hR:a*(a⁻¹*R*b)*b⁻¹=R:=by group
    have hh:=originalPredictorCostCov944 w X (a⁻¹*R*b) a b
    rw [hR,e,originalPredictorCostCov944] at hh
    rw [←hR,hu _ hh.symm]

theorem originalPredictorBranchSame944 {ι:Type} [Fintype ι]
    (w:ι→ℝ) (X:ι→SU2) (Q a b:SU2) (δ:ℝ):
    originalNativePredictorCost944 w (fun i=>a*X i*b⁻¹) (a*Q*b⁻¹)<δ↔
      originalNativePredictorCost944 w X Q<δ:=by rw [originalPredictorCostCov944]

/-- A single selected fallback label i transforms its actual predictor
sample, rather than sampling a new independent label on the lift. -/
theorem originalPredictorFallbackBond944 {ι:Type}
    (X:ι→SU2) (i:ι) (a b V:SU2) (y:ℝ):
    originalNativeBondDensity944 y ((fun j=>a*X j*b⁻¹) i) (a*V*b⁻¹)=
      originalNativeBondDensity944 y (X i) V:=
  originalNativeBondGauge944 y a b (X i) V

#print axioms originalCrossFrameSample944
#print axioms originalPredictorCostCov944
#print axioms originalPredictorMinimumCov944
#print axioms originalPredictorBranchSame944
#print axioms originalPredictorFallbackBond944
end
end XuGap
