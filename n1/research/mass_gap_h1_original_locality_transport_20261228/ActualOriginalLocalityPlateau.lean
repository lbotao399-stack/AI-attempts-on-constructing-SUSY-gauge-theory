import XuGap.ActualOriginalCrossPlateau
import XuGap.ActualNativeLocalityEventual
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : JointSpectrum H) (e : ℕ→ℝ) (he : ∀ i, 0≤e i) (hp : ∀ i, 0<e i)

def OriginalColumnBounds (F : ℕ→Module.End ℂ S.resolution.smooth) : Prop :=
  (∀ l m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i v, ‖originalNativeFieldBlock S e F l m i v‖ ≤ C*‖v‖) ∧
  (∀ (m : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ, ∀ n k, N ≤ n → N ≤ k →
      ∀ i v, ‖originalNativeFieldBlock S e F n m i v-originalNativeFieldBlock S e F k m i v‖ ≤ δ*‖v‖)

variable (F FA G GA : ℕ→Module.End ℂ S.resolution.smooth)
  (hFA : ∀ i (x y : S.resolution.smooth), ⟪(F i x:H),(y:H)⟫_ℂ=⟪(x:H),(FA i y:H)⟫_ℂ)
  (hGA : ∀ i (x y : S.resolution.smooth), ⟪(G i x:H),(y:H)⟫_ℂ=⟪(x:H),(GA i y:H)⟫_ℂ)
  (hF : OriginalColumnBounds S e F) (hG : OriginalColumnBounds S e G)
  (hA : OriginalColumnBounds S e FA) (hB : OriginalColumnBounds S e GA)

include hp hFA hGA hA hB in
theorem originalNativeLocality_plateau (z : ℂ)
    (hLocal : ∀ i, F i * G i = z • (G i * F i))
    (l m : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ n, N≤n → ∀ i,
      ‖(nativePlateauProductBlock S e
        (actualOriginalNativeBlocks S e he F hF.1 hF.2)
        (actualOriginalNativeBlocks S e he G hG.1 hG.2) l n m).data i -
        z • (nativePlateauProductBlock S e
        (actualOriginalNativeBlocks S e he G hG.1 hG.2)
        (actualOriginalNativeBlocks S e he F hF.1 hF.2) l n m).data i‖≤ε := by
  obtain ⟨C,hC,hC'⟩ := originalNativeColumn_uniform S e hp FA hA.1 hA.2 l
  obtain ⟨D,hD,hD'⟩ := originalNativeColumn_uniform S e hp G hG.1 hG.2 m
  obtain ⟨E,hE,hE'⟩ := originalNativeColumn_uniform S e hp GA hB.1 hB.2 l
  obtain ⟨K,hK,hK'⟩ := originalNativeColumn_uniform S e hp F hF.1 hF.2 m
  let δ := ε/(2*(1+C+‖z‖*E))
  have hδ : 0<δ := by positivity
  obtain ⟨N,hN⟩ := originalNativeColumn_tail S e hp G hG.2 m δ hδ
  obtain ⟨N',hN'⟩ := originalNativeColumn_tail S e hp F hF.2 m δ hδ
  refine ⟨max N N',fun n hn i => ?_⟩
  let A := ContinuousLinearMap.adjoint (originalBoundedColumn S e FA l C hC' i)
  let B := ContinuousLinearMap.adjoint (originalBoundedColumn S e GA l E hE' i)
  let V := originalBoundedColumn S e G m D hD' i
  let W := originalBoundedColumn S e F m K hK' i
  let P := S.read (auxSymbol (upperEnergyRamp n 0) (e i))
  rw [originalNativeCrossPlateau_exact S e he hp F FA G hFA hF.1 hF.2 hG.1 hG.2 l n m i C D hC' hD',
      originalNativeCrossPlateau_exact S e he hp G GA F hGA hG.1 hG.2 hF.1 hF.2 l n m i E K hE' hK']
  change ‖A*(P*V)-z • (B*(P*W))‖ ≤ ε
  have hEql : A*V=z • (B*W) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.smul_apply]
    change _ = z • ((B*W) v)
    unfold A V B W
    rw [originalNativeCrossProduct_exact S e F FA G hFA l m i C D hC' hD',
      originalNativeCrossProduct_exact S e G GA F hGA l m i E K hE' hK']
    unfold originalNativeFieldBlock
    simp only [LinearMap.comp_apply]
    rw [hLocal i,LinearMap.smul_apply,map_smul,map_smul]
  have hh : A*(P*V)-z • (B*(P*W)) = A*(P*V-V)-z • (B*(P*W-W)) := by
    rw [mul_sub,mul_sub,smul_sub,← hEql]
    abel
  rw [hh]
  have hv : ‖V-S.cut (e i*n)*V‖≤δ := by
    apply ContinuousLinearMap.opNorm_le_bound _ hδ.le
    intro v
    exact hN n ((le_max_left N N').trans hn) i v
  have hw : ‖W-S.cut (e i*n)*W‖≤δ := by
    apply ContinuousLinearMap.opNorm_le_bound _ hδ.le
    intro v
    exact hN' n ((le_max_right N N').trans hn) i v
  have ha : ‖A‖≤C := by
    unfold A
    rw [LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ hC (hC' i)
  have hb : ‖B‖≤E := by
    unfold B
    rw [LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ hE (hE' i)
  have hv' := originalPlateau_tail_of_column S e hp V n i δ hv
  have hw' := originalPlateau_tail_of_column S e hp W n i δ hw
  have h1 := (norm_mul_le A (P*V-V)).trans
    (mul_le_mul ha hv' (norm_nonneg _) hC)
  have h2 := (norm_smul z (B*(P*W-W))).trans_le
    (mul_le_mul_of_nonneg_left ((norm_mul_le B (P*W-W)).trans
      (mul_le_mul hb hw' (norm_nonneg _) hE)) (norm_nonneg z))
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have hδEq : 2*δ*(1+C+‖z‖*E)=ε := by
    unfold δ
    field_simp
    ring
  nlinarith [hδ.le]
include hp hFA hGA hA hB in
theorem originalNativeLocality_limit (U : Ultrafilter ℕ) (p q : ℕ)
    (hRowF : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e (actualOriginalNativeBlocks S e he F hF.1 hF.2) j k i‖ ≤
        C*(1+(j:ℝ)+k)^p/(1+|(j:ℝ)-k|)^N)
    (hRowG : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e (actualOriginalNativeBlocks S e he G hG.1 hG.2) j k i‖ ≤
        C*(1+(j:ℝ)+k)^q/(1+|(j:ℝ)-k|)^N)
    (z : ℂ) (hLocal : ∀ i, F i * G i = z • (G i * F i)) :
    (nativeActualRapidMapFromWindows U S e he
      (actualOriginalNativeBlocks S e he F hF.1 hF.2) hp p hRowF).linear
      (actualJointSpectrum U S e he hp).resolution *
    (nativeActualRapidMapFromWindows U S e he
      (actualOriginalNativeBlocks S e he G hG.1 hG.2) hp q hRowG).linear
      (actualJointSpectrum U S e he hp).resolution =
    z • ((nativeActualRapidMapFromWindows U S e he
      (actualOriginalNativeBlocks S e he G hG.1 hG.2) hp q hRowG).linear
      (actualJointSpectrum U S e he hp).resolution *
    (nativeActualRapidMapFromWindows U S e he
      (actualOriginalNativeBlocks S e he F hF.1 hF.2) hp p hRowF).linear
      (actualJointSpectrum U S e he hp).resolution) :=
  nativeActualRapidMap_locality_eventual U S e he hp _ _ p q hRowF hRowG z
    (originalNativeLocality_plateau S e he hp F FA G GA hFA hGA hF hG hA hB z hLocal)

#print axioms XuGap.ActualUltraPreHilbert.originalNativeLocality_limit
#print axioms XuGap.ActualUltraPreHilbert.originalNativeLocality_plateau
end ActualUltraPreHilbert
end XuGap
