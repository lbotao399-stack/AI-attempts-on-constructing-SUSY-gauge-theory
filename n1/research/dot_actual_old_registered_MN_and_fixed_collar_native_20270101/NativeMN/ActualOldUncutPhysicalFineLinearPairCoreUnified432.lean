import ActualOldUncutPhysicalFineLinearCellCoreUnified432
/-! Cross Gram between the literal physical M_f column and one
actual fine-potential positive J_f d1 alias wave. No stationary A0
substitution. Whole cell orthogonality leaves exactly one
L^4, which cancels corrected T's L^-4. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSixPhysicalRows851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "S" => actualOldDiagonalHistory432 steps

theorem actualOldPhysicalFineE1AliasPair432
    (hMf:∀r:MidResidue step.L,ActualOldFourierSymbolReceipt432
      (restrictActualRealMomentum (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L r))))
    (hMn:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryMn S step row)))
    (hNM:N.val=step.L*M.val)
    (a b:HistAlias M.val)(v:HistDoubledTwo)(c:Fin 3)(l:HistAlias step.L)(w:Fin 4×Fin 3→ℂ):
    (∑f:FC F,star (actualOldPhysicalComplexAction432
        (actualOldUncutFlatM432 (N:=N) (M:=M) steps step row)
        (actualOldFullCoarseBasis432 a v c) (.inl f))*
      actualOldFineLinearAliasRow432 (N:=N) steps step row b l w f)=
    if a=b then (M.val:ℂ)^4*(step.L:ℂ)^4*
      (∑i:Fin 4,
        ((actualOrdinaryMf S step row (actualOldMeshP432 a) l)ᴴ*
        (actualJSymbol S row.σfine row.cdfine row.fineRoot
          (histAliasMomentum step.L (actualOldMeshP432 a) l)*
          histD1 (histAliasMomentum step.L (actualOldMeshP432 a) l))) v i*w (i,c)) else 0:=by
  classical
  simp_rw [actualOldPhysicalMNFineModeRead432 steps step row hMf hMn,actualOldFineLinearAliasRow432]
  let f:=fun (x:Site N.val)(u:HistDoubledTwo)=>actualOldNativeCellMode432 step.L step.hL a
    (actualOldMfCellAmplitude432 S step row a u v) x
  let g:=fun (x:Site N.val)(u:HistDoubledTwo)(d:Fin 3)=>
    actualOldNativePeriodicWave432 (actualOldFineAliasIndex432 (M:=M) step.L
      (actualPhysicalCenteredMeshIndex432 M b) l) x*
      actualOldFineJAmplitude432 steps step row b l w u d
  have hEq:(∑q:FC F,star (f q.1.1 (registeredDoubledFace q.1.2 q.2.1)*(if q.2.2=c then 1 else 0))*
    g q.1.1 (registeredDoubledFace q.1.2 q.2.1) q.2.2)=
      ∑q:Site N.val×HistDoubledTwo×Fin 3,star (f q.1 q.2.1*(if q.2.2=c then 1 else 0))*
        g q.1 q.2.1 q.2.2:=by
    exact Fintype.sum_equiv (actualOldCoarseColoredModeEquiv432 N) _ _ (fun _=>rfl)
  change (∑q:FC F,star (f q.1.1 (registeredDoubledFace q.1.2 q.2.1)*(if q.2.2=c then 1 else 0))*
    g q.1.1 (registeredDoubledFace q.1.2 q.2.1) q.2.2)=_
  rw [hEq,Fintype.sum_prod_type]
  have hcolor (x:Site N.val):
      (∑q:HistDoubledTwo×Fin 3,star (f x q.1*(if q.2=c then 1 else 0))*g x q.1 q.2)=
      ∑u:HistDoubledTwo,star (f x u)*g x u c:=by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_eq_single c]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  simp_rw [hcolor]
  rw [Finset.sum_comm]
  dsimp only [f,g]
  simp_rw [actualOldCellAliasOnePair432 steps step row hNM a b]
  by_cases hab:a=b
  · subst b
    simp only [if_true]
    rw [←Finset.mul_sum]
    congr 1
    unfold actualOldFineJAmplitude432 actualOldMfAmplitude432
    unfold actualOldMeshP432
    simp_rw [Finset.mul_sum,Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [←Finset.sum_mul]
    ring
  · simp [hab]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldPhysicalFineE1AliasPair432
