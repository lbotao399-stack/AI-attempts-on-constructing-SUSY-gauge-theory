import ActualOldNativeBandTransportCompletePrice432
import ActualOldNativeBandBinomialSeriesPrice432
import ActualOldNativeColorPathAddScalePrice432
import ActualOldNativeBandFourierMomentUniform432
import ActualOldNativeFirstW1BandFourierUniform432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false

theorem actualOldNativeFirstW1GroupedHUniformPrice432:
    ∃w C:ℝ,0<w∧0<C∧
      ∀K:ℝ,0<K→∃η0:ℝ,0<η0∧∃B:ℝ≥0∞,B<∞∧
      ∀(L:ℕ)(hL:0<L),L%2=1→3≤L→∀a η:ℝ,0≤a→0<η→η≤η0→2*a*L≤w/2→
      ∀{n:ℕ}[NeZero n]{Read:Type}(U:Config n)(cut:NativeSite n)(rm:Link n→List Read),
        let H:=actualOldNativeFirstSmoothBandProjection432 L hL U cut η K rm a
        (∀i,actualOldNativeColorPathRowPrice432 H i≤B)∧
        (∀j,actualOldNativeColorPathColPrice432 H j≤B):=by
  obtain ⟨w,C,hw,hC,hF⟩:=actualOldNativeFirstW1BandFourierUniform432
  refine ⟨w,C,hw,hC,?_⟩
  intro K hK
  obtain ⟨T,hT,hUniform⟩:=actualOldNativeBandFourierMomentUniform432 w C hC.le hw
  let D:=ENNReal.ofReal (48*(2*K/(24:ℝ)^2))*T^2
  have hD:D≠∞:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (by simpa only [pow_two] using ENNReal.mul_ne_top hT.ne hT.ne)
  let η0:=1/(4*(D.toReal+1))
  have hη0:0<η0:=by dsimp [η0];positivity
  have hsmall:ENNReal.ofReal η0*D≤1/4:=by
    rw [←ENNReal.ofReal_toReal hD,←ENNReal.ofReal_mul hη0.le]
    rw [show (1/4:ℝ≥0∞)=ENNReal.ofReal (1/4:ℝ) by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)];norm_num]
    apply ENNReal.ofReal_le_ofReal
    dsimp [η0]
    rw [one_div,mul_comm,←div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  let Q:=ENNReal.ofReal (3/24:ℝ)*T
  have hQ:Q≠∞:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT.ne
  let B:ℝ≥0∞:=ENNReal.ofReal ‖(1/2:ℂ)‖*(1+Q*(4/3))
  have hB:B<∞:=by
    apply lt_top_iff_ne_top.mpr
    dsimp [B]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top hQ (ENNReal.div_ne_top (by norm_num) (by norm_num))⟩)
  refine ⟨η0,hη0,B,hB,?_⟩
  intro L hL ho h3 a η ha hη hηle hsp n hn Read U cut rm
  let F:=actualOldNativeOccupiedSpinFourier432 L hL .smooth
  have hf:∀z s t,‖F z s t‖≤C*Real.exp (-w*(actualOldNativeBandLiftLength432 z:ℝ)):=
    fun z s t=>(hF L hL ho h3 z s t).2
  let M:=∑'p:ActualOldNativeBandPath432,ENNReal.ofReal (actualOldNativeBandAllSpinMoment432 F L a p)
  have hM:M≤T:=hUniform F L a ha hsp hf
  have hM2:M^2≤T^2:=pow_le_pow_left' hM _
  have hprod:=actualOldNativeBandFourierBudgetProduct432 F K L a hK ha
  let A:=actualOldNativeBandTransport432 F U cut rm L a
  let E:=actualOldNativeBandError432 F U cut η K rm L a
  have hAC:=actualOldNativeBandTransportCompletePrice432 F U cut rm L a ha
  have hηbound:ENNReal.ofReal η*(ENNReal.ofReal (48*(2*K/(24:ℝ)^2))*M^2)≤1/4:=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hηle) (mul_le_mul_left' hM2 _)).trans hsmall
  have hER:∀i,actualOldNativeColorPathRowPrice432 E i≤1/4:=by
    rintro ⟨i,c⟩
    rw [actualOldNativeBandErrorRowPriceReindex432]
    exact (actualOldNativeBandErrorCompleteRow432 F U cut η K rm L a hη hK i c).trans
      ((mul_le_mul_left' (hprod.1 i.2) _).trans hηbound)
  have hECol:∀j,actualOldNativeColorPathColPrice432 E j≤1/4:=by
    rintro ⟨j,d⟩
    rw [actualOldNativeBandErrorColPriceReindex432]
    exact (actualOldNativeBandErrorCompleteCol432 F U cut η K rm L a hη hK j d).trans
      ((mul_le_mul_left' (hprod.2 j.2) _).trans hηbound)
  have hAR:∀i,actualOldNativeColorPathRowPrice432 A i≤Q:=fun i=>(hAC.1 i).trans (mul_le_mul_left' hM _)
  have hACol:∀j,actualOldNativeColorPathColPrice432 A j≤Q:=fun j=>(hAC.2 j).trans (mul_le_mul_left' hM _)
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
      (mul_le_mul_right' (hAR i) _)
  · intro j
    change actualOldNativeColorPathColPrice432 ((ActualCountableColorPath.one.add (A.mul S)).scale (1/2)) j≤B
    rw [actualOldNativeColorPathScaleColPrice432,actualOldNativeColorPathAddColPrice432,
      actualOldNativeColorPathOneColPrice432]
    apply mul_le_mul_left'
    apply add_le_add_right
    exact (actualOldNativeColorPathColMulPrice432 A S Q hACol j).trans
      (mul_le_mul_left' (hS.2 j) _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstW1GroupedHUniformPrice432
