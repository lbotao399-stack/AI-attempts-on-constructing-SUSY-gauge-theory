import XuGap.ActualCommonRNSpectralSelectedLp
import XuGap.ActualCommonRNSpectralCompactLpLinear
import XuGap.ActualCommonRNSpectralCompactComplexLinear
noncomputable section
open Set MeasureTheory Topology
open scoped CompactlySupported InnerProductSpace
namespace XuGap
variable {H K:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 (S:JointSpectrum H) (B:ℕ→H→L[ℂ]H)
 (R:closure (range B)→K→L[ℂ]K)
 (hMem:∀ f:C_c(FourMomentum,ℝ),S.read (actualCompactRealSymbol f)∈closure (range B))
 (hA:∀ x y:closure (range B), (x:H→L[ℂ]H)+(y:H→L[ℂ]H)∈closure (range B))
 (hAR:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)+(y:H→L[ℂ]H),hA x y⟩=R x+R y)
 (hC:∀ c:ℂ,∀ x:closure (range B),c•(x:H→L[ℂ]H)∈closure (range B))
 (hCR:∀ c:ℂ,∀ x:closure (range B),R ⟨c•(x:H→L[ℂ]H),hC c x⟩=c•R x)
 (hM:∀ x y:closure (range B), (x:H→L[ℂ]H)*(y:H→L[ℂ]H)∈closure (range B))
 (hMR:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)*(y:H→L[ℂ]H),hM x y⟩=R x*R y)
 (hS:∀ x:closure (range B), star (x:H→L[ℂ]H)∈closure (range B))
 (hSR:∀ x:closure (range B),R ⟨star (x:H→L[ℂ]H),hS x⟩=star (R x))




include hMR hSR in
/-- The isometric completion of the original compact spectral map is
complex-linear, on its full actual scalar Riesz L² space. -/
theorem actualSelectedSpectralLp_linear (v:K):
    let μ:=actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v
    letI:μ.Regular:=by
      dsimp [μ,actualSelectedCompactMeasure,RealRMK.rieszMeasure]
      infer_instance
    ∃ L:Lp ℂ 2 μ→ₗ[ℂ]K,Isometry L∧∀ f:C_c(FourMomentum,ℂ),
      L (actualCompactToLp μ f)=actualCompactSelectedComplexRead S B R hMem hA hC f v:=by
  dsimp only
  let μ:=actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v
  letI:μ.Regular:=by
    dsimp [μ,actualSelectedCompactMeasure,RealRMK.rieszMeasure]
    infer_instance
  obtain ⟨L,hL,hRead⟩:=actualSelectedSpectralLp_exists S B R hMem hA hAR hC hCR hM hMR hS hSR v
  let J:=actualCompactToLp μ
  have hD:DenseRange J:=actualCompactToLp_denseRange μ
  have hc:=hL.continuous
  have hAdd:∀ x y,L (x+y)=L x+L y:=by
    intro x y
    refine hD.induction_on x ?_ ?_
    · exact isClosed_eq (hc.comp (continuous_id.add continuous_const)) (hc.add continuous_const)
    · intro a
      refine hD.induction_on y ?_ ?_
      · exact isClosed_eq (hc.comp (continuous_const.add continuous_id)) (continuous_const.add hc)
      · intro b
        change L (actualCompactToLp μ a+actualCompactToLp μ b)=L (actualCompactToLp μ a)+L (actualCompactToLp μ b)
        rw [←actualCompactToLp_add,hRead,hRead,hRead,actualCompactSelectedComplexRead_add S B R hMem hA hAR hC,ContinuousLinearMap.add_apply]
  have hSmul:∀ (z:ℂ) x,L (z•x)=z•L x:=by
    intro z x
    refine hD.induction_on x ?_ ?_
    · exact isClosed_eq (hc.comp (continuous_const.smul continuous_id)) (continuous_const.smul hc)
    · intro a
      change L (z•actualCompactToLp μ a)=z•L (actualCompactToLp μ a)
      rw [←actualCompactToLp_smul,hRead,hRead,actualCompactSelectedComplexRead_smul S B R hMem hA hC hCR,ContinuousLinearMap.smul_apply]
  let T:Lp ℂ 2 μ→ₗ[ℂ]K:=⟨⟨L,hAdd⟩,hSmul⟩
  exact ⟨T,hL,hRead⟩
#print axioms XuGap.actualSelectedSpectralLp_linear
end XuGap
