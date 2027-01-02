import ActualOldNativeHeldComplexSignedRatioProductIntegral432
/-! Exact actual held signed complex Gaussian ratio product integral.
True original selected affine Δ, actual own mean/covariance, complete
ungrouped original RatioLabel product, one normalizer including phase.
No independent complex covariance fit or positive approximation. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap Matrix MeasureTheory Filter XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
 XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRowColQuadratic851
open scoped BigOperators Matrix
noncomputable section
variable {n:ℕ}[NeZero n]{I R:Type}[Fintype I][DecidableEq I][Fintype R]
local notation "G"=>Link n×Fin 3
set_option maxHeartbeats 2000000
theorem actualOldNativeHeldComplexTiltedRatioProduct432(w:Windows I G)(A:Rows G R)(O:NativeWindowRoster G)
    (hG:(fullSelectedGram w A).PosDef)(hC:(actualSymCovariance (fullSelectedGram w A) O).PosDef)
    (hWin:(w.cov A).PosDef)(hO:∀i:I,O.patch (w.loc i)=w.patch i)
    (e:I≃w.active)(he:∀i:I,(e i).val=w.loc i)(y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)
    (δ B:ℝ)(hδ:0≤δ)(hδ1:δ<1)(hB:0≤B)
    (hE:rowCap (fullSelectedGram w A*actualSymCovariance (fullSelectedGram w A) O-1) δ)
    (hA:rowCap (fullSelectedGram w A) B)(F:(I→ℝ)→ℂ):
    let g:ℝ:=(Real.sqrt y)⁻¹
    let b:=β*(g:ℂ)^2
    let GG:=fullSelectedGram w A
    let j:=fullSelectedSource w A
    let Q:=(w.cov A)⁻¹
    let q:=originalRealQuadratic944 Q
    let d:=fun z:I→ℝ=>actualOldNativeSelectedAffineEnergy432 w A (actualHeldCoordinate w A g z)-
      actualOldNativeSelectedAffineEnergy432 w A (actualHeldCoordinate w A 0 (fun _=>0))
    (∫z,Real.exp (q z/2) • F z ∂originalGaussianMeasure944 Q)=
      (originalComplexPartition944 Q b/(originalGaussianPartition944 Q:ℂ))*
        (∫z,(∏'l:RatioLabel G I,(1+(Complex.exp (ratioExponent GG O j β g w.loc z l)-1)))*
          (Complex.exp (β*(d z:ℂ))*F z)*
          (Complex.exp (-b*(q z:ℂ)/2)/originalComplexPartition944 Q b)):=by
  intro g b GG j Q q d
  have hh:=actualOldNativeHeldComplexSignedRatioProductIntegral432 w A O hG hC hWin hO e he y hy β hβ
    δ B hδ hδ1 hB hE hA (fun z=>Complex.exp (β*(d z:ℂ))*F z)
  have he:(∫z,Complex.exp ((q z:ℂ)/2-β*(d z:ℂ))*(Complex.exp (β*(d z:ℂ))*F z) ∂originalGaussianMeasure944 Q)=
      (∫z,Real.exp (q z/2) • F z ∂originalGaussianMeasure944 Q):=by
    apply integral_congr_ae
    exact Eventually.of_forall fun z=>by
      change Complex.exp ((q z:ℂ)/2-β*(d z:ℂ))*(Complex.exp (β*(d z:ℂ))*F z)=Real.exp (q z/2) • F z
      rw [Complex.real_smul,Complex.ofReal_exp,←mul_assoc,←Complex.exp_add]
      push_cast
      congr 2
      ring
  dsimp only at hh
  rw [he] at hh
  have hZr:0<originalGaussianPartition944 Q:=originalGaussianPartitionPositive944 Q hWin.inv
  have hZ:(originalGaussianPartition944 Q:ℂ)≠0:=by exact_mod_cast hZr.ne'
  apply mul_left_cancel₀ hZ
  rw [hh]
  rw [←mul_assoc]
  have hzmul : (originalGaussianPartition944 Q:ℂ) *
      (originalComplexPartition944 Q b / (originalGaussianPartition944 Q:ℂ)) =
      originalComplexPartition944 Q b := by field_simp
  rw [hzmul]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldComplexTiltedRatioProduct432
