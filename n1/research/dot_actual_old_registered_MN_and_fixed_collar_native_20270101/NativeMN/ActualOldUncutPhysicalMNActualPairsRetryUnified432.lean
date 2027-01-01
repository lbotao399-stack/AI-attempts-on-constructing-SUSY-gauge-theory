import ActualOldUncutPhysicalMNPairCoreUnified432

/-! Actual complete fine/noise/complement inner products of old flat
physical M/N. Literal mesh rows use exact physical finite labels. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSixPhysicalRows851
open scoped BigOperators Matrix
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "S" => actualOldDiagonalHistory432 steps
variable (hMf:∀r:MidResidue step.L,ActualOldFourierSymbolReceipt432
  (restrictActualRealMomentum (actualOrdinaryMfCell (actualOldDiagonalHistory432 steps) step row (actualCenteredMidResidue step.L r))))
variable (hMn:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryMn (actualOldDiagonalHistory432 steps) step row)))
variable (hN:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryN (actualOldDiagonalHistory432 steps) step row)))

include hMf hMn in
theorem actualOldPhysicalMNFineModeRead432 (a:HistAlias M.val)(v:HistDoubledTwo)(c:Fin 3)
    (u:FC F):
    actualOldPhysicalComplexAction432 (actualOldUncutFlatM432 (N:=N) (M:=M) steps step row)
      (actualOldFullCoarseBasis432 a v c) (.inl u)=
      actualOldNativeCellMode432 step.L step.hL a
        (actualOldMfCellAmplitude432 S step row a (registeredDoubledFace u.1.2 u.2.1) v) u.1.1*
      (if u.2.2=c then 1 else 0):=by
  change (∑q:CC C,(actualOldUncutFlatMf432 S step row u.1.1 q.1.1
    (registeredDoubledFace u.1.2 u.2.1) (registeredDoubledFace q.1.2 q.2.1) u.2.2 q.2.2:ℂ)*
    actualOldUncutCoarseMode432 (actualPhysicalCenteredMeshIndex432 M a) v c q)=_
  rw [actualOldCoarseModeMixedAction432 (N:=N) (M:=M) steps step row hMf
    (actualPhysicalCenteredMeshIndex432 M a) (actualPhysicalCenteredMeshInBox432 M a)]
  simp only [actualOldNativeCellMode432,actualOldMfCellAmplitude432,actualOldNativeDFT432,
    actualOldNativePeriodicWave432]
  have hp:toNativeSite ((actualOldNativeSiteEquiv432 M).symm (nativeCenteredParent step.L u.1.1))=nativeCenteredParent step.L u.1.1:=
    (actualOldNativeSiteEquiv432 M).apply_symm_apply _
  rw [hp]

include hMf hMn in
theorem actualOldPhysicalMNNoiseModeRead432 (a:HistAlias M.val)(v:HistDoubledTwo)(c:Fin 3)
    (u:BC B):
    actualOldPhysicalComplexAction432 (actualOldUncutFlatM432 (N:=N) (M:=M) steps step row)
      (actualOldFullCoarseBasis432 a v c) (.inr u)=
      actualOldNativeDFT432 M a u.1.1*
        actualOrdinaryMn S step row (actualOldMeshP432 a) u.1.2 v*
        (if u.2=c then 1 else 0):=by
  change (∑q:CC C,(actualOldUncutFlatCanonical432 (restrictActualRealMomentum (actualOrdinaryMn S step row))
    u.1.1 q.1.1 u.1.2 (registeredDoubledFace q.1.2 q.2.1) u.2 q.2.2:ℂ)*
    actualOldUncutCoarseMode432 (actualPhysicalCenteredMeshIndex432 M a) v c q)=_
  exact actualOldCoarseModeCanonicalAction432 _ hMn _ (actualPhysicalCenteredMeshInBox432 M a)
    u.1.2 v u.2 c u.1.1

include hN in
theorem actualOldPhysicalMNComplementModeRead432 (a:HistAlias M.val)(v:HistDoubledTwo)(c:Fin 3)
    (u:K):
    actualOldPhysicalComplexAction432 (actualOldUncutFlatN432 (M:=M) steps step row)
      (actualOldFullCoarseBasis432 a v c) u=
      actualOldNativeDFT432 M a u.1*
        actualOrdinaryN S step row (actualOldMeshP432 a) u.2.1 v*
        (if u.2.2=c then 1 else 0):=by
  change (∑q:CC C,(actualOldUncutFlatCanonical432 (restrictActualRealMomentum (actualOrdinaryN S step row))
    u.1 q.1.1 u.2.1 (registeredDoubledFace q.1.2 q.2.1) u.2.2 q.2.2:ℂ)*
    actualOldUncutCoarseMode432 (actualPhysicalCenteredMeshIndex432 M a) v c q)=_
  exact actualOldCoarseModeCanonicalAction432 _ hN _ (actualPhysicalCenteredMeshInBox432 M a)
    u.2.1 v u.2.2 c u.1

include hMf hMn in
theorem actualOldPhysicalMNFinePair432 (hNM:N.val=step.L*M.val)
    (a b:HistAlias M.val)(v w:HistDoubledTwo)(c d:Fin 3):
    let L0:=actualOldUncutFlatM432 (N:=N) (M:=M) steps step row
    let A:=actualOldPhysicalComplexAction432 L0 (actualOldFullCoarseBasis432 a v c)
    let B0:=actualOldPhysicalComplexAction432 L0 (actualOldFullCoarseBasis432 b w d)
    (∑f:FC F,star (A (.inl f))*B0 (.inl f))=
      if a=b ∧ c=d then (M.val:ℂ)^4*(step.L:ℂ)^4*
        (∑l:HistAlias step.L,
          ((actualOrdinaryMf S step row (actualOldMeshP432 a) l)ᴴ*
            actualOrdinaryMf S step row (actualOldMeshP432 a) l) v w) else 0:=by
  classical
  dsimp only
  simp_rw [actualOldPhysicalMNFineModeRead432 steps step row hMf hMn]
  let f:=fun (x:Site N.val)(i:HistDoubledTwo)=>actualOldNativeCellMode432 step.L step.hL a
      (actualOldMfCellAmplitude432 S step row a i v) x
  let g:=fun (x:Site N.val)(i:HistDoubledTwo)=>actualOldNativeCellMode432 step.L step.hL b
      (actualOldMfCellAmplitude432 S step row b i w) x
  have hEq:(∑q:FC F,
        star (f q.1.1 (registeredDoubledFace q.1.2 q.2.1)*(if q.2.2=c then 1 else 0))*
        (g q.1.1 (registeredDoubledFace q.1.2 q.2.1)*(if q.2.2=d then 1 else 0)))=
      ∑q:Site N.val×HistDoubledTwo×Fin 3,star (f q.1 q.2.1*(if q.2.2=c then 1 else 0))*
        (g q.1 q.2.1*(if q.2.2=d then 1 else 0)):=by
    apply Fintype.sum_equiv (actualOldCoarseColoredModeEquiv432 N)
    intro q
    rfl
  change (∑q:FC F,
        star (f q.1.1 (registeredDoubledFace q.1.2 q.2.1)*(if q.2.2=c then 1 else 0))*
        (g q.1.1 (registeredDoubledFace q.1.2 q.2.1)*(if q.2.2=d then 1 else 0)))=_
  rw [hEq,actualOldColorProductPair432]
  by_cases hc:c=d
  · subst d
    simp only [if_true,and_true]
    rw [Finset.sum_comm]
    simp_rw [f,g,actualOldPhysicalMixedModePair432 S step row hNM]
    by_cases hab:a=b
    · subst b
      simp only [if_true]
      rw [←Finset.mul_sum,Finset.sum_comm]
      rfl
    · simp [hab]
  · simp [hc]

def actualOldNoiseColorEquiv432(M:ℕ+):BC (RegisteredBond M.val)≃Site M.val×Fin 4×Fin 3 where
  toFun b:=(b.1.1,b.1.2,b.2)
  invFun r:=((r.1,r.2.1),r.2.2)
  left_inv x:=by rcases x with ⟨⟨x,i⟩,c⟩;rfl
  right_inv x:=by rcases x with ⟨x,i,c⟩;rfl

include hMf hMn in
theorem actualOldPhysicalMNNoisePair432(a b:HistAlias M.val)(v w:HistDoubledTwo)(c d:Fin 3):
    let L0:=actualOldUncutFlatM432 (N:=N) (M:=M) steps step row
    let A:=actualOldPhysicalComplexAction432 L0 (actualOldFullCoarseBasis432 a v c)
    let B0:=actualOldPhysicalComplexAction432 L0 (actualOldFullCoarseBasis432 b w d)
    (∑e:BC B,star (A (.inr e))*B0 (.inr e))=
      if a=b ∧ c=d then (M.val:ℂ)^4*
        (((actualOrdinaryMn S step row (actualOldMeshP432 a))ᴴ*
            actualOrdinaryMn S step row (actualOldMeshP432 a)) v w) else 0:=by
  classical
  dsimp only
  simp_rw [actualOldPhysicalMNNoiseModeRead432 steps step row hMf hMn]
  let f:=fun (x:Site M.val)(i:Fin 4)=>actualOldNativeDFT432 M a x*
      actualOrdinaryMn S step row (actualOldMeshP432 a) i v
  let g:=fun (x:Site M.val)(i:Fin 4)=>actualOldNativeDFT432 M b x*
      actualOrdinaryMn S step row (actualOldMeshP432 b) i w
  have hEq:(∑q:BC B,star (f q.1.1 q.1.2*(if q.2=c then 1 else 0))*
      (g q.1.1 q.1.2*(if q.2=d then 1 else 0)))=
      ∑q:Site M.val×Fin 4×Fin 3,star (f q.1 q.2.1*(if q.2.2=c then 1 else 0))*
      (g q.1 q.2.1*(if q.2.2=d then 1 else 0)):=by
    exact Fintype.sum_equiv (actualOldNoiseColorEquiv432 M) _ _ (fun _=>rfl)
  change (∑q:BC B,star (f q.1.1 q.1.2*(if q.2=c then 1 else 0))*
      (g q.1.1 q.1.2*(if q.2=d then 1 else 0)))=_
  rw [hEq,actualOldColorProductPair432]
  by_cases hc:c=d
  · subst d
    simp only [if_true,and_true]
    dsimp only [f,g]
    rw [actualOldModeShapePair432]
    by_cases hab:a=b
    · subst b; simp only [if_true]; rfl
    · simp [hab]
  · simp [hc]

include hN in
theorem actualOldPhysicalMNComplementPair432(a b:HistAlias M.val)(v w:HistDoubledTwo)(c d:Fin 3):
    let K0:=actualOldUncutFlatN432 (M:=M) steps step row
    actualOldPhysicalInner432
      (actualOldPhysicalComplexAction432 K0 (actualOldFullCoarseBasis432 a v c))
      (actualOldPhysicalComplexAction432 K0 (actualOldFullCoarseBasis432 b w d))=
      if a=b ∧ c=d then (M.val:ℂ)^4*
        (((actualOrdinaryN S step row (actualOldMeshP432 a))ᴴ*
            actualOrdinaryN S step row (actualOldMeshP432 a)) v w) else 0:=by
  classical
  dsimp only
  unfold actualOldPhysicalInner432
  simp_rw [actualOldPhysicalMNComplementModeRead432 steps step row hN]
  rw [actualOldColorProductPair432
    (fun x i=>actualOldNativeDFT432 M a x*actualOrdinaryN S step row (actualOldMeshP432 a) i v)
    (fun x i=>actualOldNativeDFT432 M b x*actualOrdinaryN S step row (actualOldMeshP432 b) i w)]
  by_cases hc:c=d
  · subst d
    simp only [if_true,and_true]
    rw [actualOldModeShapePair432]
    by_cases hab:a=b
    · subst b; simp only [if_true]; rfl
    · simp [hab]
  · simp [hc]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldPhysicalMNFinePair432
#print axioms Step17Source.Occupied.Marked.actualOldPhysicalMNNoisePair432
#print axioms Step17Source.Occupied.Marked.actualOldPhysicalMNComplementPair432
