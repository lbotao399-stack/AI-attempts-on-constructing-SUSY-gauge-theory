import ActualOldNativeColorPathPowSeriesPrice432
import ActualOldNativeBandErrorCompleteRows432
import Mathlib.Data.Nat.Choose.Bounds
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]{Read:Type}
local notation "Spin" => ActualOldNativeSpinSite432 n
local notation "Pth" => ActualOldNativeTwoBandPaths432×Fin 4

theorem actualOldNativeBandErrorRowPriceReindex432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (U:Config n)(cut:NativeSite n)(η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (i:Spin)(c:Fin 3):
    let E:=actualOldNativeBandError432 F U cut η K rm stride a
    actualOldNativeColorPathRowPrice432 E (i,c)=
      ∑'p:Pth,ENNReal.ofReal (∑j:Spin,∑d:Fin 3,E.weight i j p*‖E.coeff i j p c d‖):=by
  let E:=actualOldNativeBandError432 F U cut η K rm stride a
  let f:=fun (j:Spin)(d:Fin 3)(p:Pth)=>E.weight i j p*‖E.coeff i j p c d‖
  have hf j d p:0≤f j d p:=mul_nonneg (E.weight_nonneg i j p) (norm_nonneg _)
  unfold actualOldNativeColorPathRowPrice432 actualOldNativeColorPathMatrixPrice432 actualOldNativeColorPathEntryPrice432
  change (∑'j:Spin×Fin 3,∑'p:Pth,ENNReal.ofReal (f j.1 j.2 p))=_
  rw [ENNReal.tsum_prod',ENNReal.tsum_comm]
  calc
    _=(∑'d:Fin 3,∑'p:Pth,∑'j:Spin,ENNReal.ofReal (f j d p)):=by
      apply tsum_congr;intro d;exact ENNReal.tsum_comm
    _=(∑'p:Pth,∑'d:Fin 3,∑'j:Spin,ENNReal.ofReal (f j d p)):=ENNReal.tsum_comm
    _=(∑'p:Pth,∑'j:Spin,∑'d:Fin 3,ENNReal.ofReal (f j d p)):=by
      apply tsum_congr;intro p;exact ENNReal.tsum_comm
    _=_:=by
      simp only [tsum_fintype]
      apply tsum_congr
      intro p
      rw [ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl;intro j _;rw [ENNReal.ofReal_sum_of_nonneg (fun d _=>hf j d p)]
      · intro j _;exact Finset.sum_nonneg (fun d _=>hf j d p)

theorem actualOldNativeBandErrorColPriceReindex432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (U:Config n)(cut:NativeSite n)(η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (j:Spin)(d:Fin 3):
    let E:=actualOldNativeBandError432 F U cut η K rm stride a
    actualOldNativeColorPathColPrice432 E (j,d)=
      ∑'p:Pth,ENNReal.ofReal (∑i:Spin,∑c:Fin 3,E.weight i j p*‖E.coeff i j p c d‖):=by
  let E:=actualOldNativeBandError432 F U cut η K rm stride a
  let f:=fun (i:Spin)(c:Fin 3)(p:Pth)=>E.weight i j p*‖E.coeff i j p c d‖
  have hf i c p:0≤f i c p:=mul_nonneg (E.weight_nonneg i j p) (norm_nonneg _)
  unfold actualOldNativeColorPathColPrice432 actualOldNativeColorPathMatrixPrice432 actualOldNativeColorPathEntryPrice432
  change (∑'i:Spin×Fin 3,∑'p:Pth,ENNReal.ofReal (f i.1 i.2 p))=_
  rw [ENNReal.tsum_prod',ENNReal.tsum_comm]
  calc
    _=(∑'c:Fin 3,∑'p:Pth,∑'i:Spin,ENNReal.ofReal (f i c p)):=by
      apply tsum_congr;intro c;exact ENNReal.tsum_comm
    _=(∑'p:Pth,∑'c:Fin 3,∑'i:Spin,ENNReal.ofReal (f i c p)):=ENNReal.tsum_comm
    _=(∑'p:Pth,∑'i:Spin,∑'c:Fin 3,ENNReal.ofReal (f i c p)):=by
      apply tsum_congr;intro p;exact ENNReal.tsum_comm
    _=_:=by
      simp only [tsum_fintype]
      apply tsum_congr
      intro p
      rw [ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl;intro i _;rw [ENNReal.ofReal_sum_of_nonneg (fun c _=>hf i c p)]
      · intro i _;exact Finset.sum_nonneg (fun c _=>hf i c p)

theorem actualOldNativeBandBinomialNorm432(k:ℕ):‖actualOldNativeBandBinomialCoefficient432 k‖≤1:=by
  unfold actualOldNativeBandBinomialCoefficient432
  rw [norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_natCast,norm_pow]
  rw [show ‖(4:ℂ)‖=(4:ℝ) by norm_num]
  have h:((Nat.choose (2*k) k:ℕ):ℝ)≤(2:ℝ)^(2*k):=by
    exact_mod_cast Nat.choose_le_two_pow (2*k) k
  rw [pow_mul] at h
  norm_num at h
  exact (div_le_iff₀ (by positivity)).mpr (by simpa using h)

theorem actualOldNativeBandBinomialSeriesPrice432[DecidableEq Spin]
    (E:ActualCountableColorPath Spin Spin Read)
    (hR:∀i,actualOldNativeColorPathRowPrice432 E i≤1/4)
    (hC:∀j,actualOldNativeColorPathColPrice432 E j≤1/4):
    (∀i,actualOldNativeColorPathRowPrice432 (ActualCountableColorPath.series actualOldNativeBandBinomialCoefficient432 (E.pow)) i≤4/3)∧
    (∀j,actualOldNativeColorPathColPrice432 (ActualCountableColorPath.series actualOldNativeBandBinomialCoefficient432 (E.pow)) j≤4/3):=by
  have hg:(∑'k:ℕ,(1/4:ℝ≥0∞)^k)=4/3:=by
    rw [ENNReal.tsum_geometric]
    rw [show (1/4:ℝ≥0∞)=ENNReal.ofReal (1/4:ℝ) by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)];norm_num]
    rw [←ENNReal.ofReal_one,←ENNReal.ofReal_sub 1 (by norm_num : (0:ℝ)≤1/4)]
    rw [←ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<1-1/4)]
    norm_num [ENNReal.ofReal_div_of_pos]
  constructor
  · intro i
    rw [actualOldNativeColorPathSeriesRowPrice432,←hg]
    apply ENNReal.tsum_le_tsum
    intro k
    have hk:ENNReal.ofReal ‖actualOldNativeBandBinomialCoefficient432 k‖≤1:=by
      simpa using ENNReal.ofReal_le_ofReal (actualOldNativeBandBinomialNorm432 k)
    exact (mul_le_mul' hk (actualOldNativeColorPathPowRowPrice432 E (1/4) hR k i)).trans_eq (one_mul _)
  · intro j
    rw [actualOldNativeColorPathSeriesColPrice432,←hg]
    apply ENNReal.tsum_le_tsum
    intro k
    have hk:ENNReal.ofReal ‖actualOldNativeBandBinomialCoefficient432 k‖≤1:=by
      simpa using ENNReal.ofReal_le_ofReal (actualOldNativeBandBinomialNorm432 k)
    exact (mul_le_mul' hk (actualOldNativeColorPathPowColPrice432 E (1/4) hC k j)).trans_eq (one_mul _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandErrorRowPriceReindex432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandErrorColPriceReindex432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandBinomialSeriesPrice432
