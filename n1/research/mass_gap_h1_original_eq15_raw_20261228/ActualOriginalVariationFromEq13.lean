import XuGap.ActualOriginalProductFromEq13
import XuGap.ActualOriginalScaledVariationBound
import XuGap.ActualShiftedSmoothCore
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (S : JointSpectrum H) (e : ℕ→ℝ) (hp : ∀ i,0<e i)

structure OriginalRowModel (F : ℕ→Module.End ℂ S.resolution.smooth) where
  bounds : OriginalColumnBounds S e F
  degree : ℕ
  rows : ∀ N:ℕ,∃ C:ℝ,0≤C ∧ ∀ j k i,
    ‖nativeWindowData S e (actualOriginalNativeBlocks S e (fun i=>(hp i).le) F bounds.1 bounds.2) j k i‖≤
      C*(1+(j:ℝ)+k)^degree/(1+|(j:ℝ)-k|)^N

def actualOriginalScaledVariation (r : ℕ→ℝ) (Q : Module.End ℂ S.resolution.smooth)
    (par : Bool) (F : ℕ→Module.End ℂ S.resolution.smooth) :=
  fun i=>(↑(Real.sqrt (r i)):ℂ) • gradedDiff Q (F i) par

theorem actualOriginalScaledVariation_formal (r : ℕ→ℝ) (Q : Module.End ℂ S.resolution.smooth)
    (hq : Q.IsSymmetric) (par : Bool) (F G : ℕ→Module.End ℂ S.resolution.smooth)
    (hFG : ∀ i (u v:S.resolution.smooth),⟪(F i u:H),(v:H)⟫_ℂ=⟪(u:H),(G i v:H)⟫_ℂ)
    (i : ℕ) (u v : S.resolution.smooth) :
    ⟪(actualOriginalScaledVariation S r Q par F i u:H),(v:H)⟫_ℂ=
      ⟪(u:H),(((if par then 1 else -1:ℂ) • actualOriginalScaledVariation S r Q par G i) v:H)⟫_ℂ := by
  have h := actualGradedVariation_formal S Q (F i) (G i) hq (hFG i) par u v
  have he (A : Module.End ℂ S.resolution.smooth) : gradedDiff Q A par=gradedAction Q par A := by
    cases par <;> rfl
  unfold actualOriginalScaledVariation
  simp_rw [he,LinearMap.smul_apply,Submodule.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  rw [h]
  simp only [LinearMap.smul_apply,Submodule.coe_smul,inner_smul_right]
  ring

theorem actualOriginalVariation_column_fromEq13 (r : ℕ→ℝ) (Q : Module.End ℂ S.resolution.smooth)
    (hq : Q.IsSymmetric) (par : Bool) (F G : ℕ→Module.End ℂ S.resolution.smooth)
    (hFG : ∀ i (u v:S.resolution.smooth),⟪(F i u:H),(v:H)⟫_ℂ=⟪(u:H),(G i v:H)⟫_ℂ)
    (hF : OriginalRowModel S e hp F) (hG : OriginalRowModel S e hp G)
    (hFV : OriginalRowModel S e hp (actualOriginalScaledVariation S r Q par F))
    (hGV : OriginalRowModel S e hp (actualOriginalScaledVariation S r Q par G))
    (c : ℕ→ℝ) (m : ℕ) :
    ∃ K:ℝ,0≤K ∧ ∀ i v,
      ‖originalUncutColumn S e (fun i=> (↑(Real.sqrt (r i)):ℂ) • oddDiff Q
          (F i*G i-(↑(c i):ℂ) • 1)) m i v‖≤K*‖v‖ := by
  obtain ⟨C₁,hC₁,h₁⟩ := actualOriginalProduct_column_fromEq13 S e hp
    (actualOriginalScaledVariation S r Q par F)
    (fun i=>(if par then 1 else -1:ℂ) • actualOriginalScaledVariation S r Q par G i) G
    (actualOriginalScaledVariation_formal S r Q hq par F G hFG)
    hFV.bounds hG.bounds hFV.degree hG.degree hFV.rows hG.rows m
  obtain ⟨C₂,hC₂,h₂⟩ := actualOriginalProduct_column_fromEq13 S e hp F G
    (actualOriginalScaledVariation S r Q par G) hFG
    hF.bounds hGV.bounds hF.degree hGV.degree hF.rows hGV.rows m
  exact actualOriginalVariation_bound_fromProducts S e r F G Q par c m C₁ C₂ hC₁ hC₂ h₁ h₂

#print axioms XuGap.ActualUltraPreHilbert.actualOriginalScaledVariation_formal
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalVariation_column_fromEq13
end ActualUltraPreHilbert
end XuGap