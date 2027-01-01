import ActualOldUncutPhysicalMNModeGramCoreUnified432
import ActualOldPhysicalBasisMatrixInjectCoreUnified432
/-! Full actual original uncut physical M0ᵀM0+N0ᵀN0=I. The only
nonfinite prerequisites are the literal Fourier symbol receipts
and actual corrected metric/positive-root/complement identities
at true coarse mesh momenta. No arbitrary physical hGram. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSixPhysicalRows851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "C" => RegisteredFace M.val

variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "S" => actualOldDiagonalHistory432 steps

theorem actualOldUncutPhysicalMNGram432
    (hMf:∀r:MidResidue step.L,ActualOldFourierSymbolReceipt432
      (restrictActualRealMomentum (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L r))))
    (hMn:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryMn S step row)))
    (hN:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryN S step row)))
    (hNM:N.val=step.L*M.val)
    (bank:∀a:HistAlias M.val,ActualOldCorrectedMeshSymbolGramInputs432 steps step row (actualOldMeshP432 a)):
    let L0:=actualOldUncutFlatM432 (N:=N) (M:=M) steps step row
    let K0:=actualOldUncutFlatN432 (M:=M) steps step row
    L0.transpose*L0+K0.transpose*K0=1:=by
  dsimp only
  apply sub_eq_zero.mp
  apply actualOldPhysicalBasisMatrixInject432
  intro a b
  obtain ⟨am,av,ac⟩:=a
  obtain ⟨bm,bv,bc⟩:=b
  have he:=actualOldPhysicalMNModeWholeGram432 steps step row hMf hMn hN hNM bank
    am bm av bv ac bc
  dsimp only at he
  rw [actualOldPhysicalGramPair432,actualOldPhysicalGramPair432] at he
  change _=0
  simp only [actualOldFullCoarseBasisMode432,Matrix.sub_apply,Matrix.add_apply,Complex.ofReal_sub,
    Complex.ofReal_add,Matrix.one_apply,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]
  simp_rw [mul_sub,sub_mul,mul_add,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  unfold actualOldPhysicalInner432 at he
  simp only [mul_ite,ite_mul,mul_one,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact sub_eq_zero.mpr he

end
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualOldUncutPhysicalMNGram432
