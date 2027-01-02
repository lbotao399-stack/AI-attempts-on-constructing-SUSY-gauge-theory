import ActualOldNativeSelectedCovarianceRowPrice432
import ActualOldNativeRatioPhysicalEndpointRareBudget432
import ActualOldNativeRatioMayerHitPriceSmall432
import ActualOldNativeRatioEndpointHitTotal432
import ActualOldNativeRatioMayerSameGaussianMoment432
import ActualOldNativeGaussianComplexPhysicalUsed432
/-! Actual original physical used Gaussian ratio Mayer bound on one
and the SAME covariance D, A and j. Complete true ratio labels on
literal used coordinates, intermediates still full physical G.
Rooted rare endpoint budget closes actual positive trace hit reserve.
No independent samples or ambient dimension. -/
namespace Step17Source.Occupied.Marked
open XuGap Matrix MeasureTheory XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
 XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851
 XuGap.ActualRowColQuadratic851 XuGap.ActualRatioHalfWeightChain851
open scoped Matrix BigOperators ENNReal
noncomputable section
variable {I G R:Type}[Fintype I][DecidableEq I][Fintype G][DecidableEq G][Fintype R]
set_option maxHeartbeats 3000000
theorem actualOldNativeSelectedUsedRatioMoment432(w:Windows I G)(A:Rows G R)(O:NativeWindowRoster G)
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
    (∫⁻z,ENNReal.ofReal (‖∏l∈F,(Complex.exp (ratioExponent GG O j β g loc z l)-1)‖^p) ∂originalGaussianMeasure944 ((s•D)⁻¹))≤
      ENNReal.ofReal (((∏l∈F,2*b l)^p)*Real.exp ((p:ℝ)*(1+4*s*K)*(∑l∈F,b l))):=by
  intro D s loc GG j g b
  let e:S↪I:=⟨Subtype.val,Subtype.val_injective⟩
  have hD:D.PosDef:=hC.submatrix e.injective
  have hs:0<s:=div_pos hy hβ
  obtain ⟨hR0,hCol0⟩:=actualOldNativeSelectedCovarianceRowPrice432 w A O hO dist σ K hσ hd hsym hR
  obtain ⟨hR1,hCol1⟩:=actualOldNativeSubmatrixRowPrice432 (w.cov A) K e hR0 hCol0
  have hR2(i:S):∑k:S,|(s•D) i k|≤s*K:=by
    simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hs,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hR1 i) hs.le
  have hCol2(k:S):∑i:S,|(s•D) i k|≤s*K:=by
    simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hs,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hCol1 k) hs.le
  have hHit0(i:S):actualOldNativeRatioEndpointHit432 F b i≤ℓ+6*δ*Real.sqrt (Cβ/2)*a:=
    (actualOldNativeRatioPhysicalEndpointRareBudget432 GG O j β y Cβ hy hCβ hComplex loc dist η δ a hη hδ hδsmall ha hd
      hEr hEc hAr hAc F i).trans (add_le_add (hL i) le_rfl)
  have hb:∀l∈F,0≤b l:=fun _ _=>Real.sqrt_nonneg _
  have hPrice:∀l∈F,b l≤1:=by
    intro l hl
    obtain ⟨i,hi⟩:=actualOldNativeRatioPriceLeEndpointHit432 F b hb l hl
    exact hi.trans ((hHit0 i).trans hSmall)
  have hHit1(i:S):4*(p:ℝ)*actualOldNativeRatioEndpointHit432 F b i*(s*K)≤1:=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hHit0 i) (by positivity)) (by positivity)).trans hHit
  have hm:=actualOldNativeRatioMayerSameGaussianMoment432 GG O j β g loc F hPrice (s•D) (hD.smul hs) (s*K) (mul_pos hs hK) hR2 hCol2 p hHit1
  apply hm.trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Finset.prod_nonneg fun l hl=>mul_nonneg (by norm_num) (hb l hl)) _)
  apply Real.exp_le_exp.mpr
  have htotal:=actualOldNativeRatioEndpointHitTotal432 F b hb
  have hh:=mul_le_mul_of_nonneg_left htotal (show 0≤2*(p:ℝ)*(s*K) by positivity)
  nlinarith only [hh]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedUsedRatioMoment432
