import XuGap.ActualCommonRNSpectralLpExtension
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
/-- Each vector in the actual selected Gram Hilbert fiber obtains an
isometric map from its actual scalar Riesz L² space to that very fiber.
This is the full density extension of compact physical spectral reads;
no abstract cyclic spectral representation is assumed. -/
theorem actualSelectedSpectralLp_exists (v:K):
    let μ:=actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v
    letI:μ.Regular:=by
      dsimp [μ,actualSelectedCompactMeasure,RealRMK.rieszMeasure]
      infer_instance
    ∃ L:Lp ℂ 2 μ→K,Isometry L∧∀ f:C_c(FourMomentum,ℂ),
      L (actualCompactToLp μ f)=actualCompactSelectedComplexRead S B R hMem hA hC f v:=by
  dsimp only
  let μ:=actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v
  letI:μ.Regular:=by
    dsimp [μ,actualSelectedCompactMeasure,RealRMK.rieszMeasure]
    infer_instance
  let J:=actualCompactToLp μ
  let A:=fun f:C_c(FourMomentum,ℂ)=>actualCompactSelectedComplexRead S B R hMem hA hC f v
  have hD:DenseRange J:=actualCompactToLp_denseRange μ
  apply actualDenseIsometricExtension J hD A
  intro f g
  rw [dist_eq_norm,dist_eq_norm]
  change ‖actualCompactSelectedComplexRead S B R hMem hA hC f v-
      actualCompactSelectedComplexRead S B R hMem hA hC g v‖=‖actualCompactToLp μ f-actualCompactToLp μ g‖
  rw [←ContinuousLinearMap.sub_apply,←actualCompactSelectedComplexRead_sub S B R hMem hA hAR hC hCR,
    ←actualCompactToLp_sub μ]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [actualSelectedCompactMeasure_complexSquare S B R hMem hA hAR hC hCR hM hMR hS hSR,
    actualCompactToLp_square μ]

#print axioms XuGap.actualSelectedSpectralLp_exists
end XuGap
