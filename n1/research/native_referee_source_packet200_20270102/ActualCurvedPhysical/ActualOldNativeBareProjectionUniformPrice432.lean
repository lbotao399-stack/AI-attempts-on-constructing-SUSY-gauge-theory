import ActualOldNativeBareHTPrice432
import ActualOldNativeBareCappedBlockQuarter432
import ActualOldNativeBareSignGroupedSeriesRows432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false

theorem actualOldNativeBareProjectionUniformPrice432:
    ∃a0:ℝ,0<a0∧∃B:ℝ≥0∞,B<∞∧
      ∀(a:ℝ),0≤a→a≤a0→∀{n:ℕ}[NeZero n]{Read:Type}
      (V:Config n)(cut:NativeSite n)(rm:Link n→List Read),
      let P:=actualOldNativeBareInitialCutColorProjectionBank432 cut V rm 1 a
      (∀i,actualOldNativeColorPathRowPrice432 P i≤B)∧
      (∀j,actualOldNativeColorPathColPrice432 P j≤B):=by
  obtain ⟨a0,ha0,hD⟩:=actualOldNativeBareCappedBlockQuarter432
  let k:=actualOldNativeBareBlockLength432
  let h:=ENNReal.ofReal (Real.exp (a0*1*(32*(2*1+5:ℕ)^4:ℝ))*actualOldNativeBareHMass432)
  let b:=ENNReal.ofReal (Real.exp (a0*1*(32*(2*2+5:ℕ)^4:ℝ))*actualOldNativeBareTMass432)
  let c:ℝ≥0∞:=(4/3)*(∑r∈Finset.range k,b^r)
  let B:=ENNReal.ofReal ‖(1/2:ℂ)‖*(1+ENNReal.ofReal ‖(1/16:ℂ)‖*(h*c))
  have hc:c≠∞:=ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
    (ENNReal.sum_ne_top.mpr (fun r _=>ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  have hB:B<∞:=by
    apply lt_top_iff_ne_top.mpr
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.one_ne_top,ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc)⟩)
  refine ⟨a0,ha0,B,hB,?_⟩
  intro a ha ha' n hn Read V cut rm
  let H:=actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutH432 cut V) 1 rm 1 a
  let T:=actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutSlack432 cut V) 2 rm 1 a
  let D:=actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutCappedPower432 cut V k) (2*k) rm 1 a
  have hW(rad:ℕ):Real.exp (a*(1:ℝ)*(32*(2*rad+5:ℕ)^4:ℝ))≤
      Real.exp (a0*(1:ℝ)*(32*(2*rad+5:ℕ)^4:ℝ)):=by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha' (by norm_num)) (by positivity)
  have hHR:∀i,actualOldNativeColorPathRowPrice432 H i≤h:=by
    intro i
    rw [actualOldNativeBareBlockRowPriceRead432]
    apply ENNReal.ofReal_le_ofReal
    simp only [Nat.cast_one]
    exact mul_le_mul (hW 1) ((actualOldNativeBareCutHPrice432 cut V).1 _) (Finset.sum_nonneg (fun j _=>norm_nonneg _)) (Real.exp_nonneg _)
  have hHC:∀j,actualOldNativeColorPathColPrice432 H j≤h:=by
    intro j
    rw [actualOldNativeBareBlockColPriceRead432]
    apply ENNReal.ofReal_le_ofReal
    simp only [Nat.cast_one]
    exact mul_le_mul (hW 1) ((actualOldNativeBareCutHPrice432 cut V).2 _) (Finset.sum_nonneg (fun i _=>norm_nonneg _)) (Real.exp_nonneg _)
  have hTR:∀i,actualOldNativeColorPathRowPrice432 T i≤b:=by
    intro i
    rw [actualOldNativeBareBlockRowPriceRead432]
    apply ENNReal.ofReal_le_ofReal
    simp only [Nat.cast_one]
    exact mul_le_mul (hW 2) ((actualOldNativeBareCutSlackPrice432 cut V).1 _) (Finset.sum_nonneg (fun j _=>norm_nonneg _)) (Real.exp_nonneg _)
  have hTC:∀j,actualOldNativeColorPathColPrice432 T j≤b:=by
    intro j
    rw [actualOldNativeBareBlockColPriceRead432]
    apply ENNReal.ofReal_le_ofReal
    simp only [Nat.cast_one]
    exact mul_le_mul (hW 2) ((actualOldNativeBareCutSlackPrice432 cut V).2 _) (Finset.sum_nonneg (fun i _=>norm_nonneg _)) (Real.exp_nonneg _)
  have hD':=(hD a ha ha' V cut rm)
  let E:=ActualCountableColorPath.series (fun _=>(1:ℂ))
    (fun j:ℕ=>ActualCountableColorPath.series (fun r=>(signCoeff (j*k+r):ℂ))
      (fun r=>if r<k then (D.pow j).mul (T.pow r) else ActualCountableColorPath.zero))
  have hE:=actualOldNativeBareSignGroupedSeriesRows432 D T k b hD'.1 hTR hD'.2 hTC
  constructor
  · intro i
    change actualOldNativeColorPathRowPrice432 ((ActualCountableColorPath.one.add ((H.mul E).scale (1/16))).scale (1/2)) i≤B
    rw [actualOldNativeColorPathScaleRowPrice432,actualOldNativeColorPathAddRowPrice432,
      actualOldNativeColorPathOneRowPrice432,actualOldNativeColorPathScaleRowPrice432]
    apply mul_le_mul_left'
    apply add_le_add_right
    apply mul_le_mul_left'
    exact (actualOldNativeColorPathRowMulPrice432 H E c hE.1 i).trans (mul_le_mul_right' (hHR i) _)
  · intro j
    change actualOldNativeColorPathColPrice432 ((ActualCountableColorPath.one.add ((H.mul E).scale (1/16))).scale (1/2)) j≤B
    rw [actualOldNativeColorPathScaleColPrice432,actualOldNativeColorPathAddColPrice432,
      actualOldNativeColorPathOneColPrice432,actualOldNativeColorPathScaleColPrice432]
    apply mul_le_mul_left'
    apply add_le_add_right
    apply mul_le_mul_left'
    exact (actualOldNativeColorPathColMulPrice432 H E h hHC j).trans (mul_le_mul_left' (hE.2 j) _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareProjectionUniformPrice432
