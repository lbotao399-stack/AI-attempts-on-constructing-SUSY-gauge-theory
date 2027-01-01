import ActualOldUncutPhysicalNoiseLinearPair432

/-! Actual arbitrary fine alias potential versus the SAME centered
straight coarse Q1 mode. The corrected T transfer cancels the mixed
cell normalization once. No stationary A0 restriction. -/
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
local notation "O" => actualOrdinaryPoleStep S step

def actualOldCenteredStraightAliasAmp432(a:HistAlias M.val)(l:HistAlias step.L)
    (w:Fin 4×Fin 3→ℂ)(i:Fin 4)(c:Fin 3):ℂ:=
   histFilter step.L step.J (histAliasMomentum step.L (actualOldMeshP432 a) l) i*w(i,c)

structure ActualOldMeshLinearTransferInputs432(a:HistAlias M.val) where
  hTf:ActualOrdinaryCorrectedTTransferAt432 S step (-(actualOldMeshP432 a))
  hJf:∀l:HistAlias step.L,let k:=histAliasMomentum step.L (actualOldMeshP432 a) l
    let Jf:=actualJSymbol S row.σfine row.cdfine row.fineRoot k
    Jfᴴ*Jf=actualModifiedH S row.σfine k
  hKf:∀l:HistAlias step.L,let k:=histAliasMomentum step.L (actualOldMeshP432 a) l
    (actualModifiedHinv S row.σfine k).IsHermitian∧IsUnit (actualModifiedHinv S row.σfine k)
  hTd:∀l:HistAlias step.L,actualRegularTAliasDual S step (actualOldMeshP432 a) l=
    (actualRegularTAlias S step (actualOldMeshP432 a) l)ᴴ
  hJo:actualComplexSymbolDual (actualJSymbol O row.σout row.cdout row.outRoot) (actualOldMeshP432 a)=
    (actualJSymbol O row.σout row.cdout row.outRoot (actualOldMeshP432 a))ᴴ
  hD:(histD1star (actualOldMeshP432 a))ᴴ=histD1 (actualOldMeshP432 a)

variable (hMf:∀r:MidResidue step.L,ActualOldFourierSymbolReceipt432
  (restrictActualRealMomentum (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L r))))
variable (hMn:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryMn S step row)))
variable (cutC:Paper.Lattice M)(hNM:N.val=step.L*M.val)
variable (hodd:step.L%2=1)(hκ:0<step.κ)
variable (bank:∀a:HistAlias M.val,ActualOldMeshLinearTransferInputs432 steps step row a)

theorem actualOldPhysicalOneAliasTransfer432
    (a b:HistAlias M.val)(v:HistDoubledTwo)(c:Fin 3)(l:HistAlias step.L)(w:Fin 4×Fin 3→ℂ):
    (∑f:FC F,star (actualPhysicalComplexMatrixAction432
        (actualOldUncutFlatM432 (N:=N) (M:=M) steps step row)
        (actualOldFullCoarseBasis432 a v c) (.inl f))*
      actualOldFineLinearAliasRow432 (N:=N) steps step row b l w f)=
    (∑e:BC B,star (actualPhysicalComplexMatrixAction432
        (actualOldUncutFlatM432 (N:=N) (M:=M) steps step row)
        (actualOldFullCoarseBasis432 a v c) (.inr e))*
      actualOldCoarseLinearNoiseMode432 step b
        (fun e=>actualOldCenteredStraightAliasAmp432 step b l w e.1 e.2) e):=by
  rw [actualOldPhysicalFineE1AliasPair432 steps step row hMf hMn cutC hNM,
    actualOldPhysicalNoiseE1Pair432 steps step row hMf hMn cutC]
  by_cases hab:a=b
  · subst b
    simp only [if_pos rfl]
    let G:=bank a
    rw [actualOldFineLinearSymbolTransfer432 steps step row hodd (actualOldMeshP432 a) G.hTf l
        (G.hJf l) (G.hKf l) (G.hTd l) G.hJo,
      actualOldNoiseLinearSymbolTransfer432 steps step row (actualOldMeshP432 a) hκ G.hD G.hJo]
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_assoc]
    unfold actualOldCenteredStraightAliasAmp432 histF1Diag
    simp [Matrix.mul_apply,Matrix.diagonal_apply,Finset.sum_ite_eq,Finset.mem_univ,
      if_true,mul_zero,zero_mul,←mul_assoc,←Finset.mul_sum]
    have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
    field_simp [hL] <;> ring
  · simp [hab]

/-- A true coarse gradient gives zero in the measured output
curvature amplitude; the rooted Q's extra endpoint term is
therefore killed by the very same actual noise receiver. -/
theorem actualOldCoarseGradientModeKilled432
    (a:HistAlias M.val)(v:HistDoubledTwo)(c:Fin 3)(w:Fin 3→ℂ):
    actualOldCoarseJAmplitude432 steps step row a
      (fun z=>histQ (actualOldMeshP432 a) z.1*w z.2) v c=0:=by
  unfold actualOldCoarseJAmplitude432
  have hg (i:HistTwo): ∑j:Fin 4,histD1 (actualOldMeshP432 a) i j*
        (histQ (actualOldMeshP432 a) j*w c)=0:=by
    rw [actualHistD1FaceRead432]
    ring
  simp_rw [Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [←mul_assoc,←Finset.mul_sum,hg,mul_zero,Finset.sum_const_zero]

theorem actualOldNoiseGradientModeKilled432
    (a b:HistAlias M.val)(v:HistDoubledTwo)(c:Fin 3)(w:Fin 3→ℂ):
    (∑e:BC B,star (actualPhysicalComplexMatrixAction432
        (actualOldUncutFlatM432 (N:=N) (M:=M) steps step row)
        (actualOldFullCoarseBasis432 a v c) (.inr e))*
      actualOldCoarseLinearNoiseMode432 step b
        (fun i=>histQ (actualOldMeshP432 b) i.1*w i.2) e)=0:=by
  rw [actualOldPhysicalNoiseE1Pair432 steps step row hMf hMn cutC]
  by_cases hab:a=b
  · subst b
    simp only [if_pos rfl]
    rw [actualOldNoiseLinearSymbolTransfer432 steps step row _ hκ (bank a).hD (bank a).hJo]
    change (M.val:ℂ)^4*actualOldCoarseJAmplitude432 steps step row a _ v c=0
    rw [actualOldCoarseGradientModeKilled432,mul_zero]
  · simp [hab]

end
end Step17Source.Occupied.Marked
