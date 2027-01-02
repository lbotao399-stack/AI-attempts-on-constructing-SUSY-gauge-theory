import ActualOldNativeDirectSmoothCorrectorCommonJet432
import ActualOldNativeFirstW1ContourFullPrice432
import ActualNativeFlatScalarWordTsumFubini432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
theorem actualOldNativeFirstW1ContourCorrectorFlatScalarTsumPrice432:
    ∃η M K:ℝ,0<η∧0<M∧0<K∧
    ∀(L:ℕ)(hL:0<L),L%2=1→3≤L→
    ∀(t:ℝ)(n m:ℕ)[NeZero n][NeZero m](hn:n=L*m)(Read:Type)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ),
    0≤a→a≤η/(2*(L:ℝ)^3)→
    let ζ:=actualOldOrdinaryGramContourPoint432 (((actualOldOrdinaryHistoryGramQuantitativeConstant432 5*(L:ℝ))⁻¹)^2) M t
    let A:=actualOldNativeCompressionCorrector432 1 L (by decide) hL hn ζ (fun _=>1) cut rm a
    (∀i:ActualOldNativeSpinCompression432 n m,(∑'j:ActualOldNativeSpinCompression432 n m,∑'p:LiftVector,ENNReal.ofReal (A.weight i j p*‖A.coeff i j p 0 0‖))≤ENNReal.ofReal (K*(L:ℝ)^14))∧
    (∀j:ActualOldNativeSpinCompression432 n m,(∑'i:ActualOldNativeSpinCompression432 n m,∑'p:LiftVector,ENNReal.ofReal (A.weight i j p*‖A.coeff i j p 0 0‖))≤ENNReal.ofReal (K*(L:ℝ)^14)):=by
  obtain ⟨η,M,K,hη,hM,hK,hAll⟩:=actualOldNativeFirstW1ContourCorrectorFullPrice432
  refine ⟨η,M,K,hη,hM,hK,?_⟩
  intro L hL ho h3 t n m hnz hmz hn Read cut rm a ha haL
  let ζ:=actualOldOrdinaryGramContourPoint432 (((actualOldOrdinaryHistoryGramQuantitativeConstant432 5*(L:ℝ))⁻¹)^2) M t
  let A:=actualOldNativeCompressionCorrector432 1 L (by decide) hL hn ζ (fun _=>1) cut rm a
  constructor
  · intro i
    let g:=fun (j:ActualOldNativeSpinCompression432 n m)(p:LiftVector)=>A.weight i j p*‖A.coeff i j p 0 0‖
    have hg j p:0≤g j p:=mul_nonneg (A.weight_nonneg i j p) (norm_nonneg _)
    have h:=(hAll L hL ho h3 t n m hn Read (fun _=>1) cut rm a ha haL i 0 0).1
    have hS:Summable (fun p:LiftVector=>∑j:ActualOldNativeSpinCompression432 n m,g j p):=by
      simpa only [g,A,mul_comm] using h.1
    change (∑'j,∑'p,ENNReal.ofReal (g j p))≤_
    rw [actualNativePositiveFiniteTsumFubini432 g hg,←ENNReal.ofReal_tsum_of_nonneg (fun p=>Finset.sum_nonneg (fun j _=>hg j p)) hS]
    apply ENNReal.ofReal_le_ofReal
    simpa only [g,A,mul_comm] using h.2
  · intro j
    let g:=fun (i:ActualOldNativeSpinCompression432 n m)(p:LiftVector)=>A.weight i j p*‖A.coeff i j p 0 0‖
    have hg i p:0≤g i p:=mul_nonneg (A.weight_nonneg i j p) (norm_nonneg _)
    have h:=(hAll L hL ho h3 t n m hn Read (fun _=>1) cut rm a ha haL j 0 0).2
    have hS:Summable (fun p:LiftVector=>∑i:ActualOldNativeSpinCompression432 n m,g i p):=by
      simpa only [g,A,mul_comm] using h.1
    change (∑'i,∑'p,ENNReal.ofReal (g i p))≤_
    rw [actualNativePositiveFiniteTsumFubini432 g hg,←ENNReal.ofReal_tsum_of_nonneg (fun p=>Finset.sum_nonneg (fun i _=>hg i p)) hS]
    apply ENNReal.ofReal_le_ofReal
    simpa only [g,A,mul_comm] using h.2

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstW1ContourCorrectorFlatScalarTsumPrice432
