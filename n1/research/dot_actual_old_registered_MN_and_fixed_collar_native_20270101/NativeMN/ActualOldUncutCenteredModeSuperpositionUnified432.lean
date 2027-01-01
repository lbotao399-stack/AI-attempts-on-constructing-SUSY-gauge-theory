import ActualOldUncutPhysicalOneAliasTransferCoreUnified432

/-! All actual physical fine aliases, coarse noise and rooted
endpoint gradients, at once. This is the literal complete physical
linear mode receiver, not a stationary A0 restriction or new M.
Identification of actual rooted Q and native curvature field
with their expansions is an explicit separate source. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSixPhysicalRows851
noncomputable section
open scoped BigOperators Matrix
set_option maxHeartbeats 2000000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (hMf:∀r:MidResidue step.L,ActualOldFourierSymbolReceipt432
  (restrictActualRealMomentum (actualOrdinaryMfCell (actualOldDiagonalHistory432 steps) step row (actualCenteredMidResidue step.L r))))
variable (hMn:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryMn (actualOldDiagonalHistory432 steps) step row)))
variable (hNM:N.val=step.L*M.val)(hodd:step.L%2=1)(hκ:0<step.κ)
variable (bank:∀a:HistAlias M.val,ActualOldMeshLinearTransferInputs432 steps step row a)

def actualOldCompleteFineLinearModes432
    (A:HistAlias M.val→HistAlias step.L→Fin 4×Fin 3→ℂ)(f:FC F):ℂ:=
  ∑a:HistAlias M.val,∑l:HistAlias step.L,actualOldFineLinearAliasRow432 (N:=N) steps step row a l (A a l) f

def actualOldCompleteNoiseLinearModes432
    (A:HistAlias M.val→HistAlias step.L→Fin 4×Fin 3→ℂ)
    (B0:HistAlias M.val→Fin 4×Fin 3→ℂ)
    (γ:HistAlias M.val→Fin 3→ℂ)(e:BC B):ℂ:=
  (∑a:HistAlias M.val,actualOldCoarseLinearNoiseMode432 step a (B0 a) e)-
  (∑a:HistAlias M.val,∑l:HistAlias step.L,actualOldCoarseLinearNoiseMode432 step a
    (fun u=>actualOldCenteredStraightAliasAmp432 step a l (A a l) u.1 u.2) e)-
  (∑a:HistAlias M.val,actualOldCoarseLinearNoiseMode432 step a
    (fun i=>histQ (actualOldMeshP432 a) i.1*γ a i.2) e)

def actualOldCompleteCoarseLinearModes432
    (B0:HistAlias M.val→Fin 4×Fin 3→ℂ)(f:CC C):ℂ:=
  ∑a:HistAlias M.val,actualOldCoarseLinearJMode432 steps step row a (B0 a) f

include hMf hMn hNM hodd hκ bank in
theorem actualOldCompleteCenteredModePair432
    (A:HistAlias M.val→HistAlias step.L→Fin 4×Fin 3→ℂ)
    (B0:HistAlias M.val→Fin 4×Fin 3→ℂ)
    (γ:HistAlias M.val→Fin 3→ℂ)
    (a:HistAlias M.val)(v:HistDoubledTwo)(c:Fin 3):
    let e:InputRow F B→ℂ:=fun r=>match r with
      | .inl f=>actualOldCompleteFineLinearModes432 steps step row A f
      | .inr q=>actualOldCompleteNoiseLinearModes432 step A B0 γ q
    let E:=actualOldCompleteCoarseLinearModes432 steps step row B0
    actualOldPhysicalInner432 (actualOldPhysicalComplexAction432
        (actualOldUncutFlatM432 (N:=N) (M:=M) steps step row)
        (actualOldFullCoarseBasis432 a v c)) e=
      actualOldPhysicalInner432 (actualOldFullCoarseBasis432 a v c) E:=by
  dsimp only
  unfold actualOldPhysicalInner432
  rw [Fintype.sum_sum_type]
  simp only [actualOldCompleteFineLinearModes432,actualOldCompleteNoiseLinearModes432,
    actualOldCompleteCoarseLinearModes432]
  simp_rw [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [Finset.sum_comm (s:=(Finset.univ:Finset (FC F)))]
  simp_rw [Finset.sum_comm (s:=(Finset.univ:Finset (FC F)))]
  simp_rw [Finset.sum_comm (s:=(Finset.univ:Finset (BC B)))]
  rw [Finset.sum_comm (s:=(Finset.univ:Finset (CC C)))]
  simp_rw [actualOldPhysicalOneAliasTransfer432 steps step row hMf hMn hNM hodd hκ bank,
    actualOldNoiseGradientModeKilled432 steps step row hMf hMn hκ bank]
  simp only [Finset.sum_const_zero,sub_zero]
  have he:∀b:HistAlias M.val,
    (∑q:BC B,star (actualOldPhysicalComplexAction432
        (actualOldUncutFlatM432 (N:=N) (M:=M) steps step row)
        (actualOldFullCoarseBasis432 a v c) (.inr q))*actualOldCoarseLinearNoiseMode432 step b (B0 b) q)=
      actualOldPhysicalInner432 (actualOldFullCoarseBasis432 a v c)
        (actualOldCoarseLinearJMode432 steps step row b (B0 b)):=fun b=>
    actualOldPhysicalNoiseToCoarseE1Mode432 steps step row hMf hMn hκ
      (fun a=>(bank a).hD) (fun a=>(bank a).hJo) a b v c (B0 b)
  simp_rw [he,actualOldPhysicalInner432]
  abel

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldCompleteCenteredModePair432
