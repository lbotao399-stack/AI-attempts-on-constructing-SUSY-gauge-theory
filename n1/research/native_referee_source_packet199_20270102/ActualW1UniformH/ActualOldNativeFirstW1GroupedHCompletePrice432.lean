import ActualOldNativeBandTransportCompletePrice432
import ActualOldNativeBandBinomialSeriesPrice432
import ActualOldNativeColorPathAddScalePrice432
import ActualOldNativeBandErrorChooseSmall432
import ActualOldNativeFirstW1BandFourierUniform432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false

theorem actualOldNativeFirstW1GroupedHCompletePrice432:
    ∃w C:ℝ,0<w∧0<C∧
      ∀(L:ℕ)(hL:0<L),L%2=1→3≤L→∀a K:ℝ,0≤a→0<K→2*a*L≤w/2→
      ∃η:ℝ,0<η∧∃B:ℝ≥0∞,B<∞∧
      ∀{n:ℕ}[NeZero n]{Read:Type}(U:Config n)(cut:NativeSite n)(rm:Link n→List Read),
        let H:=actualOldNativeFirstSmoothBandProjection432 L hL U cut η K rm a
        (∀i,actualOldNativeColorPathRowPrice432 H i≤B)∧
        (∀j,actualOldNativeColorPathColPrice432 H j≤B):=by
  obtain ⟨w,C,hw,hC,hF⟩:=actualOldNativeFirstW1BandFourierUniform432
  refine ⟨w,C,hw,hC,?_⟩
  intro L hL ho h3 a K ha hK hsp
  let F:=actualOldNativeOccupiedSpinFourier432 L hL .smooth
  have hf:∀z s t,‖F z s t‖≤C*Real.exp (-w*(actualOldNativeBandLiftLength432 z:ℝ)):=
    fun z s t=>(hF L hL ho h3 z s t).2
  obtain ⟨η,hη,hE⟩:=actualOldNativeBandErrorChooseSmall432 F L a w C K hC.le hw ha hK hsp hf
  let M:=∑'p:ActualOldNativeBandPath432,ENNReal.ofReal (actualOldNativeBandAllSpinMoment432 F L a p)
  have hM:M<∞:=actualOldNativeBandFourierMomentFinite432 F L a w C hC.le hw ha hsp hf
  let Q:=ENNReal.ofReal (3/24:ℝ)*M
  have hQ:Q≠∞:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM.ne
  let B:ℝ≥0∞:=ENNReal.ofReal ‖(1/2:ℂ)‖*(1+Q*(4/3))
  have hB:B<∞:=by
    apply lt_top_iff_ne_top.mpr
    dsimp [B]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top hQ (ENNReal.div_ne_top (by norm_num) (by norm_num))⟩)
  refine ⟨η,hη,B,hB,?_⟩
  intro n hn Read U cut rm
  let A:=actualOldNativeBandTransport432 F U cut rm L a
  let E:=actualOldNativeBandError432 F U cut η K rm L a
  have hAC:=actualOldNativeBandTransportCompletePrice432 F U cut rm L a ha
  have hEC:=hE U cut rm
  have hER:∀i,actualOldNativeColorPathRowPrice432 E i≤1/4:=by
    rintro ⟨i,c⟩
    rw [actualOldNativeBandErrorRowPriceReindex432]
    exact hEC.1 i c
  have hECol:∀j,actualOldNativeColorPathColPrice432 E j≤1/4:=by
    rintro ⟨j,d⟩
    rw [actualOldNativeBandErrorColPriceReindex432]
    exact hEC.2 j d
  let S:=ActualCountableColorPath.series actualOldNativeBandBinomialCoefficient432 E.pow
  have hS:=actualOldNativeBandBinomialSeriesPrice432 E hER hECol
  constructor
  · intro i
    change actualOldNativeColorPathRowPrice432 ((ActualCountableColorPath.one.add (A.mul S)).scale (1/2)) i≤B
    rw [actualOldNativeColorPathScaleRowPrice432,actualOldNativeColorPathAddRowPrice432,
      actualOldNativeColorPathOneRowPrice432]
    apply mul_le_mul_left'
    apply add_le_add_right
    exact (actualOldNativeColorPathRowMulPrice432 A S (4/3) hS.1 i).trans
      (mul_le_mul_right' (hAC.1 i) _)
  · intro j
    change actualOldNativeColorPathColPrice432 ((ActualCountableColorPath.one.add (A.mul S)).scale (1/2)) j≤B
    rw [actualOldNativeColorPathScaleColPrice432,actualOldNativeColorPathAddColPrice432,
      actualOldNativeColorPathOneColPrice432]
    apply mul_le_mul_left'
    apply add_le_add_right
    exact (actualOldNativeColorPathColMulPrice432 A S Q hAC.2 j).trans
      (mul_le_mul_left' (hS.2 j) _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstW1GroupedHCompletePrice432
