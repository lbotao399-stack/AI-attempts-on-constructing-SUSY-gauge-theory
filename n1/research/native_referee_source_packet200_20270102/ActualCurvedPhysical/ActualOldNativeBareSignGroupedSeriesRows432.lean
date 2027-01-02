import ActualOldNativeBareCutProjectionPaths432
import ActualOldNativeColorPathPowSeriesPrice432
import ActualOldNativeColorPathAddScalePrice432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
variable {I J Read:Type}

theorem actualOldNativeBareSignCoeffNorm432(k:ℕ):‖(signCoeff k:ℂ)‖≤1:=by
  have h:∀j:ℕ,0≤signCoeff j∧signCoeff j≤1:=by
    intro j
    induction j with
    | zero=>norm_num [signCoeff]
    | succ j ih=>
      rw [signCoeff]
      have h0:0≤((j:ℝ)+1/2)/((j:ℝ)+1):=by positivity
      have h1:((j:ℝ)+1/2)/((j:ℝ)+1)≤1:=by
        apply (div_le_iff₀ (by positivity)).mpr
        linarith
      exact ⟨mul_nonneg h0 ih.1,(mul_le_mul_of_nonneg_right h1 ih.1).trans (by simpa using ih.2)⟩
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h k).1]
  exact (h k).2

theorem actualOldNativeColorPathZeroRowPrice432(i:I×Fin 3):
    actualOldNativeColorPathRowPrice432 (ActualCountableColorPath.zero:ActualCountableColorPath I J Read) i=0:=by
  unfold actualOldNativeColorPathRowPrice432 actualOldNativeColorPathMatrixPrice432 actualOldNativeColorPathEntryPrice432
  change (∑'j:J×Fin 3,∑'p:Empty,_) = _
  simp
theorem actualOldNativeColorPathZeroColPrice432(j:J×Fin 3):
    actualOldNativeColorPathColPrice432 (ActualCountableColorPath.zero:ActualCountableColorPath I J Read) j=0:=by
  unfold actualOldNativeColorPathColPrice432 actualOldNativeColorPathMatrixPrice432 actualOldNativeColorPathEntryPrice432
  change (∑'i:I×Fin 3,∑'p:Empty,_) = _
  simp

theorem actualOldNativeBareSignGroupedSeriesRows432[DecidableEq I](D T:ActualCountableColorPath I I Read)
    (k:ℕ)(b:ℝ≥0∞)(hDR:∀i,actualOldNativeColorPathRowPrice432 D i≤1/4)
    (hTR:∀i,actualOldNativeColorPathRowPrice432 T i≤b)
    (hDC:∀j,actualOldNativeColorPathColPrice432 D j≤1/4)
    (hTC:∀j,actualOldNativeColorPathColPrice432 T j≤b):
    let P:=fun j:ℕ=>ActualCountableColorPath.series (fun r=>(signCoeff (j*k+r):ℂ))
      (fun r=>if r<k then (D.pow j).mul (T.pow r) else ActualCountableColorPath.zero)
    let E:=ActualCountableColorPath.series (fun _=>1) P
    let B:ℝ≥0∞:=(4/3)*(∑r∈Finset.range k,b^r)
    (∀i,actualOldNativeColorPathRowPrice432 E i≤B)∧(∀j,actualOldNativeColorPathColPrice432 E j≤B):=by
  let P:=fun j:ℕ=>ActualCountableColorPath.series (fun r=>(signCoeff (j*k+r):ℂ))
    (fun r=>if r<k then (D.pow j).mul (T.pow r) else ActualCountableColorPath.zero)
  let E:=ActualCountableColorPath.series (fun _=>1) P
  let B:=∑r∈Finset.range k,b^r
  have hgeom:(∑'j:ℕ,(1/4:ℝ≥0∞)^j)=4/3:=by
    rw [ENNReal.tsum_geometric]
    rw [show (1/4:ℝ≥0∞)=ENNReal.ofReal (1/4:ℝ) by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)];norm_num]
    rw [←ENNReal.ofReal_one,←ENNReal.ofReal_sub 1 (by norm_num : (0:ℝ)≤1/4)]
    rw [←ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<1-1/4)]
    norm_num [ENNReal.ofReal_div_of_pos]
  have hsum(j:ℕ):(∑'r:ℕ,if r<k then (1/4:ℝ≥0∞)^j*b^r else 0)=(1/4:ℝ≥0∞)^j*B:=by
    rw [tsum_eq_sum (s:=Finset.range k)]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [if_pos (Finset.mem_range.mp hr)]
    · intro r hr
      exact if_neg (fun h=>hr (Finset.mem_range.mpr h))
  have hProw(j:ℕ)(i:I×Fin 3):actualOldNativeColorPathRowPrice432 (P j) i≤(1/4:ℝ≥0∞)^j*B:=by
    dsimp only [P]
    rw [actualOldNativeColorPathSeriesRowPrice432,←hsum]
    apply ENNReal.tsum_le_tsum
    intro r
    by_cases hr:r<k
    · rw [if_pos hr,if_pos hr]
      have hc:ENNReal.ofReal ‖(signCoeff (j*k+r):ℂ)‖≤1:=by
        simpa using ENNReal.ofReal_le_ofReal (actualOldNativeBareSignCoeffNorm432 (j*k+r))
      have hd:=actualOldNativeColorPathPowRowPrice432 D (1/4) hDR j
      have ht:=actualOldNativeColorPathPowRowPrice432 T b hTR r
      exact (mul_le_mul' hc ((actualOldNativeColorPathRowMulPrice432 (D.pow j) (T.pow r) (b^r) ht i).trans
        (mul_le_mul_right' (hd i) _))).trans_eq (one_mul _)
    · rw [if_neg hr,if_neg hr,actualOldNativeColorPathZeroRowPrice432,mul_zero]
  have hPcol(j:ℕ)(i:I×Fin 3):actualOldNativeColorPathColPrice432 (P j) i≤(1/4:ℝ≥0∞)^j*B:=by
    dsimp only [P]
    rw [actualOldNativeColorPathSeriesColPrice432,←hsum]
    apply ENNReal.tsum_le_tsum
    intro r
    by_cases hr:r<k
    · rw [if_pos hr,if_pos hr]
      have hc:ENNReal.ofReal ‖(signCoeff (j*k+r):ℂ)‖≤1:=by
        simpa using ENNReal.ofReal_le_ofReal (actualOldNativeBareSignCoeffNorm432 (j*k+r))
      have hd:=actualOldNativeColorPathPowColPrice432 D (1/4) hDC j
      have ht:=actualOldNativeColorPathPowColPrice432 T b hTC r
      exact (mul_le_mul' hc ((actualOldNativeColorPathColMulPrice432 (D.pow j) (T.pow r) ((1/4:ℝ≥0∞)^j) hd i).trans
        (mul_le_mul_left' (ht i) _))).trans_eq (one_mul _)
    · rw [if_neg hr,if_neg hr,actualOldNativeColorPathZeroColPrice432,mul_zero]
  constructor
  · intro i
    change actualOldNativeColorPathRowPrice432 E i≤(4/3)*B
    dsimp only [E]
    rw [actualOldNativeColorPathSeriesRowPrice432,←hgeom,←ENNReal.tsum_mul_right]
    simp only [norm_one,ENNReal.ofReal_one,one_mul]
    exact ENNReal.tsum_le_tsum (fun j=>hProw j i)
  · intro i
    change actualOldNativeColorPathColPrice432 E i≤(4/3)*B
    dsimp only [E]
    rw [actualOldNativeColorPathSeriesColPrice432,←hgeom,←ENNReal.tsum_mul_right]
    simp only [norm_one,ENNReal.ofReal_one,one_mul]
    exact ENNReal.tsum_le_tsum (fun j=>hPcol j i)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareSignGroupedSeriesRows432
