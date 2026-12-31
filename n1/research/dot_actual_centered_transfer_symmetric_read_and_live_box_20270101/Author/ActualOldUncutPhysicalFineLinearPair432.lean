import ActualOldUncutCenteredJReadAgreement432

/-! Cross Gram between the literal physical M_f column and one
actual fine-potential positive J_f d1 alias wave. No stationary A0
substitution. Whole cell orthogonality leaves exactly one
L^4, which cancels corrected T's L^-4. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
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

theorem actualOldCellAliasOnePair432(hNM:N.val=step.L*M.val)
    (a b:HistAlias M.val)(u v:HistDoubledTwo)(l:HistAlias step.L)(z:ℂ):
    (∑x:Site N.val,star (actualOldNativeCellMode432 step.L step.hL a
      (actualOldMfCellAmplitude432 S step row a u v) x)*
      (actualOldNativePeriodicWave432
        (actualOldFineAliasIndex432 (M:=M) step.L (actualPhysicalCenteredMeshIndex432 M b) l) x*z))=
      if a=b then (M.val:ℂ)^4*(step.L:ℂ)^4*
        (star (actualOldMfAmplitude432 S step row a u v l)*z) else 0:=by
  simp_rw [actualOldFineAliasNativeWave432 step.L step.hL hNM]
  have hmode:∀x:Site N.val,
    (actualPhysicalCenteredMeshWave432 M (actualPhysicalCenteredMeshIndex432 M b) 0
      (nativeCenteredParent step.L x)*
      Complex.exp (Complex.I*(∑i,histAliasMomentum step.L (actualOldMeshP432 b) l i*
        (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x) i:ℂ))))*z=
    actualOldNativeCellMode432 step.L step.hL b
      (fun r=>actualAliasPhysicalPhase432 step.L (actualOldMeshP432 b) l r*z) x:=by
    intro x
    unfold actualOldNativeCellMode432 actualOldNativeDFT432 actualOldNativePeriodicWave432
      actualAliasPhysicalPhase432 actualCenteredMidResidue
    rw [(actualOldNativeSiteEquiv432 M).apply_symm_apply]
    push_cast
    ring
  simp_rw [hmode]
  rw [actualOldNativeCellModePair432 step.L step.hL hNM]
  by_cases hab:a=b
  · subst b
    simp only [if_pos rfl]
    have hz:∀r:MidResidue step.L,actualAliasPhysicalPhase432 step.L (actualOldMeshP432 a) l r*z=
      ∑k:HistAlias step.L,actualAliasPhysicalPhase432 step.L (actualOldMeshP432 a) k r*
        (if k=l then z else 0):=by intro r; simp
    simp_rw [actualOldMfCellAmplitudeAlias432,hz]
    rw [actualOldAliasCellGram432 step.L step.hL]
    simp
    ring
  · simp [hab]

def actualOldFineJAmplitude432(a:HistAlias M.val)(l:HistAlias step.L)
    (w:Fin 4×Fin 3→ℂ)(u:HistDoubledTwo)(c:Fin 3):ℂ:=
  let k:=histAliasMomentum step.L (actualOldMeshP432 a) l
  ∑i:Fin 4,(actualJSymbol S row.σfine row.cdfine row.fineRoot k*histD1 k) u i*w(i,c)

def actualOldFineLinearAliasRow432(a:HistAlias M.val)(l:HistAlias step.L)
    (w:Fin 4×Fin 3→ℂ)(f:FC F):ℂ:=
  actualOldNativePeriodicWave432
    (actualOldFineAliasIndex432 (M:=M) step.L (actualPhysicalCenteredMeshIndex432 M a) l) f.1.1*
      actualOldFineJAmplitude432 steps step row a l w
        (registeredDoubledFace f.1.2 f.2.1) f.2.2

theorem actualOldPhysicalFineE1AliasPair432
    (hMf:∀r:MidResidue step.L,ActualOldFourierSymbolReceipt432
      (restrictActualRealMomentum (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L r))))
    (hMn:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryMn S step row)))
    (cutC:Paper.Lattice M)(hNM:N.val=step.L*M.val)
    (a b:HistAlias M.val)(v:HistDoubledTwo)(c:Fin 3)(l:HistAlias step.L)(w:Fin 4×Fin 3→ℂ):
    (∑f:FC F,star (actualPhysicalComplexMatrixAction432
        (actualOldUncutFlatM432 (N:=N) (M:=M) steps step row)
        (actualOldFullCoarseBasis432 a v c) (.inl f))*
      actualOldFineLinearAliasRow432 (N:=N) steps step row b l w f)=
    if a=b then (M.val:ℂ)^4*(step.L:ℂ)^4*
      (∑i:Fin 4,
        ((actualOrdinaryMf S step row (actualOldMeshP432 a) l)ᴴ*
        (actualJSymbol S row.σfine row.cdfine row.fineRoot
          (histAliasMomentum step.L (actualOldMeshP432 a) l)*
          histD1 (histAliasMomentum step.L (actualOldMeshP432 a) l))) v i*w(i,c)) else 0:=by
  classical
  simp_rw [actualOldFullCoarseBasis432,actualOldUncutMModeRead432 steps step row hMf hMn
    cutC _ (actualPhysicalCenteredMeshInBox432 M _),actualOldFineLinearAliasRow432]
  simp only [Fintype.sum_prod_type,map_mul,map_ite,map_one,map_zero]
  -- Reorder original positive face/slot/color labels before physical site pair.
  simp_rw [Finset.sum_comm (s:=(Finset.univ:Finset (Site N.val)))]
  have hcell(u:HistDoubledTwo)(z:Fin 3):=
    actualOldCellAliasOnePair432 steps step row hNM a b u v l
      (actualOldFineJAmplitude432 steps step row b l w u z)
  simp only [actualOldNativeCellMode432,actualOldMfCellAmplitude432,actualOldNativeDFT432,
    actualOldNativePeriodicWave432,(actualOldNativeSiteEquiv432 M).apply_symm_apply] at hcell
  simp_rw [←mul_assoc]
  simp_rw [hcell]
  by_cases hab:a=b
  · subst b
    simp only [if_pos rfl]
    unfold actualOldFineJAmplitude432 actualOldMfAmplitude432
    rw [←Fintype.sum_prod_type,←Fintype.sum_equiv actualOldDoubledFaceEquiv432 _ _ (fun _=>rfl)]
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.mul_sum,Finset.sum_comm,
      mul_comm,mul_left_comm,mul_assoc]
  · simp [hab]

end
end Step17Source.Occupied.Marked
