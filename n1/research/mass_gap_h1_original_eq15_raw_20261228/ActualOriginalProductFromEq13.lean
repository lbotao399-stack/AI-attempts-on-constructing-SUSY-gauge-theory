import XuGap.ActualOriginalProductBoundFromRows
import XuGap.ActualOriginalLocalityPlateau
noncomputable section
set_option maxHeartbeats 1000000
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (S : JointSpectrum H) (e : ℕ→ℝ) (hp : ∀ i,0<e i)
variable (F FA G : ℕ→Module.End ℂ S.resolution.smooth)
variable (hFA : ∀ i (u v:S.resolution.smooth),⟪(F i u:H),(v:H)⟫_ℂ=⟪(u:H),(FA i v:H)⟫_ℂ)
variable (hF : OriginalColumnBounds S e F) (hG : OriginalColumnBounds S e G)
variable (dF dG : ℕ)
variable (hFR : ∀ N:ℕ,∃ C:ℝ,0≤C ∧ ∀ j k i,
    ‖nativeWindowData S e (actualOriginalNativeBlocks S e (fun i=>(hp i).le) F hF.1 hF.2) j k i‖≤
      C*(1+(j:ℝ)+k)^dF/(1+|(j:ℝ)-k|)^N)
variable (hGR : ∀ N:ℕ,∃ C:ℝ,0≤C ∧ ∀ j k i,
    ‖nativeWindowData S e (actualOriginalNativeBlocks S e (fun i=>(hp i).le) G hG.1 hG.2) j k i‖≤
      C*(1+(j:ℝ)+k)^dG/(1+|(j:ℝ)-k|)^N)

include hp hFA hFR hGR in
theorem actualOriginalProduct_column_fromEq13 (m:ℕ) :
    ∃ C:ℝ,0≤C ∧ ∀ i v,‖originalUncutColumn S e (fun i=>F i*G i) m i v‖≤C*‖v‖ := by
  obtain ⟨CF,hCF,hFR'⟩ := hFR (dF+2)
  obtain ⟨CG,hCG,hGR'⟩ := hGR (dF+2+dG+2)
  have hFe (i j k:ℕ) (v:H) :
      ‖actualEvenWindow S (e i) j (F i (actualEvenWindowCore S (e i) k v))‖≤
        CF*(1+((2*j:ℕ):ℝ)+((2*k:ℕ):ℝ))^dF/(1+|((2*j:ℕ):ℝ)-((2*k:ℕ):ℝ)|)^(dF+2)*‖v‖ := by
    rw [← actualOriginalEvenRow_native S e (fun i=>(hp i).le) F hF.1 hF.2 j k i v]
    exact (nativeWindowData S e (actualOriginalNativeBlocks S e (fun i=>(hp i).le) F hF.1 hF.2)
      (2*j) (2*k) i).le_of_opNorm_le (hFR' _ _ _) v
  have hGe (i j k:ℕ) (v:H) :
      ‖actualEvenWindow S (e i) j (G i (actualEvenWindowCore S (e i) k v))‖≤
        CG*(1+((2*j:ℕ):ℝ)+((2*k:ℕ):ℝ))^dG/(1+|((2*j:ℕ):ℝ)-((2*k:ℕ):ℝ)|)^(dF+2+dG+2)*‖v‖ := by
    rw [← actualOriginalEvenRow_native S e (fun i=>(hp i).le) G hG.1 hG.2 j k i v]
    exact (nativeWindowData S e (actualOriginalNativeBlocks S e (fun i=>(hp i).le) G hG.1 hG.2)
      (2*j) (2*k) i).le_of_opNorm_le (hGR' _ _ _) v
  obtain ⟨C,hC,hB⟩ := actualOriginalProduct_bound_fromRows S e hp F FA G hFA dF dG hCF hCG hFe hGe m
  refine ⟨C,hC,fun i v=>?_⟩
  have hEq : originalSmoothCut S (e i*(2*((m:ℝ)+1))) (S.cut (e i*m) v)=
      originalSmoothCut S (e i*m) v := by
    apply Subtype.ext
    change S.cut (e i*(2*((m:ℝ)+1))) (S.cut (e i*m) v)=S.cut (e i*m) v
    rw [← ContinuousLinearMap.mul_apply,S.nested_reverse_actual]
    exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) m]) (hp i).le
  have h := hB i (S.cut (e i*m) v)
  rw [hEq] at h
  exact h.trans (mul_le_mul_of_nonneg_left ((S.cut_band (e i*m)).apply v) hC)

#print axioms XuGap.ActualUltraPreHilbert.actualOriginalProduct_column_fromEq13
end ActualUltraPreHilbert
end XuGap