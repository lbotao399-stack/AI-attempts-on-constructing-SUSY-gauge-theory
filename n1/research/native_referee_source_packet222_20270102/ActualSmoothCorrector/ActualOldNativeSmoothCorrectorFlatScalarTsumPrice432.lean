import ActualOldNativeDirectSmoothCorrectorCommonJet432
import ActualOldNativeFirstW1CorrectorFullPrice432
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
theorem actualOldNativeSmoothFlatScalarTsumPrice432(L:ℕ)(hL:0<L)(hn:n=L*m)
 (cut:NativeSite n)(rm:Link n→List Read)(a:ℝ)(ha:0≤a):
 let A:=actualOldNativeSmoothColorColumn432 L hL hn (fun _=>1) cut rm a
 let BR:=Real.exp (a*(16*L))*Real.sqrt L/(L:ℝ)^3
 let BC:=Real.exp (a*(16*L))*(L:ℝ)*Real.sqrt L
 (∀i:ActualOldNativeSpinSite432 n,(∑'j:ActualOldNativeSpinSite432 m,∑'p:ActualOldNativeSmoothPathChoice432 L,ENNReal.ofReal (A.weight i j p*‖A.coeff i j p 0 0‖))≤ENNReal.ofReal BR)∧
 (∀j:ActualOldNativeSpinSite432 m,(∑'i:ActualOldNativeSpinSite432 n,∑'p:ActualOldNativeSmoothPathChoice432 L,ENNReal.ofReal (A.weight i j p*‖A.coeff i j p 0 0‖))≤ENNReal.ofReal BC):=by
  let A:=actualOldNativeSmoothColorColumn432 L hL hn (fun _=>1) cut rm a
  constructor
  · intro i
    let g:=fun (j:ActualOldNativeSpinSite432 m)(p:ActualOldNativeSmoothPathChoice432 L)=>A.weight i j p*‖A.coeff i j p 0 0‖
    have hg j p:0≤g j p:=mul_nonneg (A.weight_nonneg i j p) (norm_nonneg _)
    change (∑'j,∑'p,ENNReal.ofReal (g j p))≤_
    rw [actualNativePositiveFiniteTsumFubini432 g hg]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun p=>Finset.sum_nonneg (fun j _=>hg j p)) (by exact (hasSum_fintype _).summable)]
    apply ENNReal.ofReal_le_ofReal
    rw [tsum_fintype,Finset.sum_comm]
    have h:= (actualOldNativeSmoothColumnFullPrice432 L hL hn (fun _=>1) cut rm a ha i (default:ActualOldNativeSpinSite432 m) 0 0).1
    simpa only [g,A,mul_comm] using h
  · intro j
    let g:=fun (i:ActualOldNativeSpinSite432 n)(p:ActualOldNativeSmoothPathChoice432 L)=>A.weight i j p*‖A.coeff i j p 0 0‖
    have hg i p:0≤g i p:=mul_nonneg (A.weight_nonneg i j p) (norm_nonneg _)
    change (∑'i,∑'p,ENNReal.ofReal (g i p))≤_
    rw [actualNativePositiveFiniteTsumFubini432 g hg]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun p=>Finset.sum_nonneg (fun i _=>hg i p)) (by exact (hasSum_fintype _).summable)]
    apply ENNReal.ofReal_le_ofReal
    rw [tsum_fintype,Finset.sum_comm]
    have h:= (actualOldNativeSmoothColumnFullPrice432 L hL hn (fun _=>1) cut rm a ha (default:ActualOldNativeSpinSite432 n) j 0 0).2
    simpa only [g,A,mul_comm] using h
theorem actualOldNativeFirstW1CorrectorFlatScalarTsumPrice432:
    ∃η K:ℝ,0<η∧0<K∧
    ∀(L:ℕ)(hL:0<L),L%2=1→3≤L→
    ∀(n m:ℕ)[NeZero n][NeZero m](hn:n=L*m)(Read:Type)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ),
    0≤a→a≤η/(2*(L:ℝ)^3)→
    let A:=actualOldNativeCompressionCorrector432 1 L (by decide) hL hn 0 (fun _=>1) cut rm a
    (∀i:ActualOldNativeSpinCompression432 n m,(∑'j:ActualOldNativeSpinCompression432 n m,∑'p:LiftVector,ENNReal.ofReal (A.weight i j p*‖A.coeff i j p 0 0‖))≤ENNReal.ofReal (K*(L:ℝ)^14))∧
    (∀j:ActualOldNativeSpinCompression432 n m,(∑'i:ActualOldNativeSpinCompression432 n m,∑'p:LiftVector,ENNReal.ofReal (A.weight i j p*‖A.coeff i j p 0 0‖))≤ENNReal.ofReal (K*(L:ℝ)^14)):=by
  obtain ⟨η,K,hη,hK,hAll⟩:=actualOldNativeFirstW1CorrectorFullPrice432
  refine ⟨η,K,hη,hK,?_⟩
  intro L hL ho h3 n m hnz hmz hn Read cut rm a ha haL
  let A:=actualOldNativeCompressionCorrector432 1 L (by decide) hL hn 0 (fun _=>1) cut rm a
  constructor
  · intro i
    let g:=fun (j:ActualOldNativeSpinCompression432 n m)(p:LiftVector)=>A.weight i j p*‖A.coeff i j p 0 0‖
    have hg j p:0≤g j p:=mul_nonneg (A.weight_nonneg i j p) (norm_nonneg _)
    have h:=(hAll L hL ho h3 n m hn Read (fun _=>1) cut rm a ha haL i 0 0).1
    have hS:Summable (fun p:LiftVector=>∑j:ActualOldNativeSpinCompression432 n m,g j p):=by
      simpa only [g,A,mul_comm] using h.1
    change (∑'j,∑'p,ENNReal.ofReal (g j p))≤_
    rw [actualNativePositiveFiniteTsumFubini432 g hg,←ENNReal.ofReal_tsum_of_nonneg (fun p=>Finset.sum_nonneg (fun j _=>hg j p)) hS]
    apply ENNReal.ofReal_le_ofReal
    simpa only [g,A,mul_comm] using h.2
  · intro j
    let g:=fun (i:ActualOldNativeSpinCompression432 n m)(p:LiftVector)=>A.weight i j p*‖A.coeff i j p 0 0‖
    have hg i p:0≤g i p:=mul_nonneg (A.weight_nonneg i j p) (norm_nonneg _)
    have h:=(hAll L hL ho h3 n m hn Read (fun _=>1) cut rm a ha haL j 0 0).2
    have hS:Summable (fun p:LiftVector=>∑i:ActualOldNativeSpinCompression432 n m,g i p):=by
      simpa only [g,A,mul_comm] using h.1
    change (∑'i,∑'p,ENNReal.ofReal (g i p))≤_
    rw [actualNativePositiveFiniteTsumFubini432 g hg,←ENNReal.ofReal_tsum_of_nonneg (fun p=>Finset.sum_nonneg (fun i _=>hg i p)) hS]
    apply ENNReal.ofReal_le_ofReal
    simpa only [g,A,mul_comm] using h.2

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSmoothFlatScalarTsumPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstW1CorrectorFlatScalarTsumPrice432
