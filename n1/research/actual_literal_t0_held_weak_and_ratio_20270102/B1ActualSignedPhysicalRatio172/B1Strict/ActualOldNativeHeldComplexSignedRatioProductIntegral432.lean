import ActualOldNativeComplexSignedRatioIntegral432
import ActualOldNativeHeldComplexPhysicalReweight432
import ActualOldNativeRatioAllLabelProduct432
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
theorem actualOldNativeHeldComplexSignedRatioProductIntegral432(w:Windows I G)(A:Rows G R)(O:NativeWindowRoster G)
    (hG:(fullSelectedGram w A).PosDef)(hC:(actualSymCovariance (fullSelectedGram w A) O).PosDef)
    (hWin:(w.cov A).PosDef)(hO:∀i:I,O.patch (w.loc i)=w.patch i)
    (e:I≃w.active)(he:∀i:I,(e i).val=w.loc i)(y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)
    (δ B:ℝ)(hδ:0≤δ)(hδ1:δ<1)(hB:0≤B)
    (hE:rowCap (fullSelectedGram w A*actualSymCovariance (fullSelectedGram w A) O-1) δ)
    (hA:rowCap (fullSelectedGram w A) B)(f:(I→ℝ)→ℂ):
    let g:ℝ:=(Real.sqrt y)⁻¹
    let b:=β*(g:ℂ)^2
    let GG:=fullSelectedGram w A
    let j:=fullSelectedSource w A
    let Q:=(w.cov A)⁻¹
    let q:=originalRealQuadratic944 Q
    let d:=fun z:I→ℝ=>actualOldNativeSelectedAffineEnergy432 w A (actualHeldCoordinate w A g z)-
      actualOldNativeSelectedAffineEnergy432 w A (actualHeldCoordinate w A 0 (fun _=>0))
    (originalGaussianPartition944 Q:ℂ)*(∫z,Complex.exp ((q z:ℂ)/2-β*(d z:ℂ))*f z ∂originalGaussianMeasure944 Q)=
      originalComplexPartition944 Q b*(∫z,(∏'l:RatioLabel G I,(1+(Complex.exp (ratioExponent GG O j β g w.loc z l)-1)))*f z*
          (Complex.exp (-b*(q z:ℂ)/2)/originalComplexPartition944 Q b)):=by
  intro g b GG j Q q d
  have hb:0<b.re:=by
    change 0<(β*(g:ℂ)^2).re
    rw [←Complex.ofReal_pow]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact mul_pos hβ (pow_pos (inv_pos.2 (Real.sqrt_pos.2 hy)) _)
  have h:=actualOldNativeComplexSignedRatioIntegral432 Q hWin.inv b β hb d f
  change _=_ at h
  rw [h]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun z=>by
    change Complex.exp (-β*(d z:ℂ)+b*(q z:ℂ)/2)*f z*(Complex.exp (-b*(q z:ℂ)/2)/originalComplexPartition944 Q b)=_
    let loc:I↪G:=⟨fun i=>(e i).val,fun i k h=>e.injective (Subtype.ext h)⟩
    have hl:loc=w.loc:=Function.Embedding.ext he
    let zz:=actualOldNativeActiveZeroExtension432 w.active e z
    let Rexp:ℂ:=-β*(g:ℂ)*((zz⬝ᵥ(GG*ᵥactualFullMean GG O j+j):ℝ):ℂ)+
      β*(g:ℂ)^2/2*((zz⬝ᵥ(((actualSymCovariance GG O)⁻¹-GG)*ᵥzz):ℝ):ℂ)
    have hprod:=actualOldNativeRatioAllLabelProduct432 GG O hC δ B hδ hδ1 hB hE hA j β g w.active e z
    change HasProd (fun l:RatioLabel G I=>1+(Complex.exp (ratioExponent GG O j β g loc z l)-1)) (Complex.exp Rexp) at hprod
    rw [hl] at hprod
    dsimp only
    rw [hprod.tprod_eq]
    have hex:=actualOldNativeHeldComplexPhysicalReweight432 w A O hG hC hO e he y hy β z
    change -β*(d z:ℂ)+(q z:ℂ)/2=Rexp+(1-b)/2*(q z:ℂ) at hex
    have heq:-β*(d z:ℂ)+b*(q z:ℂ)/2=Rexp:=by
      linear_combination hex
    rw [heq]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldComplexSignedRatioProductIntegral432
