import ActualOldNativeSelectedUsedRatioMoment432
import ActualOldNativeGaussianComplexMagnitudeLIntegral432
import ActualOldNativeRatioMayerMeasurable432
/-! Actual original complex normalized ratio Mayer magnitude Lp
on the literal used covariance D; correct physical modulus once,
no per-factor independent law. Genuine full rooted rare budget
and true comparison Gaussian carry the same original factors. -/
namespace Step17Source.Occupied.Marked
open XuGap Matrix MeasureTheory XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
 XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851
 XuGap.ActualRowColQuadratic851 XuGap.ActualRatioHalfWeightChain851
open scoped Matrix BigOperators ENNReal
noncomputable section
variable {I G R:Type}[Fintype I][DecidableEq I][Fintype G][DecidableEq G][Fintype R]
set_option maxHeartbeats 3000000
theorem actualOldNativeSelectedUsedComplexRatioMoment432(w:Windows I G)(A:Rows G R)(O:NativeWindowRoster G)
    (hO:∀i:I,O.patch (w.loc i)=w.patch i)(hC:(w.cov A).PosDef)
    (dist:G→G→ℝ)(σ K:ℝ)(hσ:0≤σ)(hK:0<K)(hd:∀i j,0≤dist i j)(hsym:∀i j,dist i j=dist j i)
    (hR:actualOldNativeWeightBoth432 dist σ (actualRtilde (fullSelectedGram w A) O 0) K)
    (S:Finset I)(y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)(Cβ:ℝ)(hCβ:0≤Cβ)(hComplex:‖β‖≤Cβ*y)
    (η δ a:ℝ)(hη:0≤η)(hδ:0≤δ)(hδsmall:δ≤1/4)(ha:0≤a)
    (hEr:rowCap (halfWeight dist η (fullSelectedGram w A*actualSymCovariance (fullSelectedGram w A) O-1)) δ)
    (hEc:colCap (halfWeight dist η (fullSelectedGram w A*actualSymCovariance (fullSelectedGram w A) O-1)) δ)
    (hAr:rowCap (halfWeight dist η (fullSelectedGram w A)) a)(hAc:colCap (halfWeight dist η (fullSelectedGram w A)) a)
    [DecidableEq (RatioLabel G S)] (F:Finset (RatioLabel G S))(p:ℕ)(ℓ:ℝ)
    (hL:∀i:S,ratioPrice (fullSelectedGram w A) O (fullSelectedSource w A) β (Real.sqrt y)⁻¹
       ((⟨Subtype.val,Subtype.val_injective⟩:S↪I).trans w.loc) (.linear i)≤ℓ)
    (hSmall:ℓ+6*δ*Real.sqrt (Cβ/2)*a≤1)
    (hHit:4*(p:ℝ)*(ℓ+6*δ*Real.sqrt (Cβ/2)*a)*((y/β.re)*K)≤1):
    let D:=(w.cov A).submatrix (fun i:S=>i.val) (fun i:S=>i.val)
    let s:=y/β.re
    let loc: S↪G:=(⟨Subtype.val,Subtype.val_injective⟩:S↪I).trans w.loc
    let GG:=fullSelectedGram w A
    let j:=fullSelectedSource w A
    let g:ℝ:=(Real.sqrt y)⁻¹
    let b:=ratioPrice GG O j β g loc
    let Q:=y⁻¹•D⁻¹
    (∫⁻z,ENNReal.ofReal (‖∏l∈F,(Complex.exp (ratioExponent GG O j β g loc z l)-1)‖^p*
        ‖Complex.exp (-β*(originalRealQuadratic944 Q z:ℂ)/2)/originalComplexPartition944 Q β‖))≤
      ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card S:ℝ)/2))*
        ENNReal.ofReal (((∏l∈F,2*b l)^p)*Real.exp ((p:ℝ)*(1+4*s*K)*(∑l∈F,b l))):=by
  intro D s loc GG j g b Q
  let e:S↪I:=⟨Subtype.val,Subtype.val_injective⟩
  have hD:D.PosDef:=hC.submatrix e.injective
  let f:=fun z:S→ℝ=>‖∏l∈F,(Complex.exp (ratioExponent GG O j β g loc z l)-1)‖^p
  have hf:Measurable f:=((actualOldNativeRatioMayerProductMeasurable432 GG O j β g loc F).norm).pow_const p
  have h0:∀z,0≤f z:=fun z=>pow_nonneg (norm_nonneg _) _
  have he:=actualOldNativeGaussianComplexMagnitudeLIntegral432 D hD y hy β hβ f hf h0
  change (∫⁻z,ENNReal.ofReal (f z*‖Complex.exp (-β*(originalRealQuadratic944 Q z:ℂ)/2)/originalComplexPartition944 Q β‖))=
    ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card S:ℝ)/2))*(∫⁻z,ENNReal.ofReal (f z) ∂originalGaussianMeasure944 ((s•D)⁻¹)) at he
  change (∫⁻z,ENNReal.ofReal (f z*‖Complex.exp (-β*(originalRealQuadratic944 Q z:ℂ)/2)/originalComplexPartition944 Q β‖))≤_
  rw [he]
  apply mul_le_mul_left'
  exact actualOldNativeSelectedUsedRatioMoment432 w A O hO hC dist σ K hσ hK hd hsym hR S y hy β hβ Cβ hCβ hComplex η δ a hη hδ hδsmall ha hEr hEc hAr hAc F p ℓ hL hSmall hHit
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedUsedComplexRatioMoment432
