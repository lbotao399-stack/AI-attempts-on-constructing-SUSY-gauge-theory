import ActualOldUncutPhysicalMixedPair432
import ActualOrdinaryCorrectedWholeGram432

/-! Actual full physical gauge Gram on the registered coarse mesh
basis. The diagonal momentum block is the actual corrected whole
M/N symbol (not a new Gram hypothesis). Cross momentum blocks
vanish from the same physical parent character. -/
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
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "S" => actualOldDiagonalHistory432 steps

def actualOldFullCoarseBasis432(a:HistAlias M.val)(v:HistDoubledTwo)(c:Fin 3):CC C→ℂ:=
  actualOldUncutCoarseMode432 (actualPhysicalCenteredMeshIndex432 M a) v c

def actualOldPhysicalInner432{I:Type}[Fintype I](f g:I→ℂ):ℂ:=∑i,star (f i)*g i

/-- The symbol receipts are the actual corrected T metric, roots,
and complement bank, all on the same old Wilson-start history. -/
structure ActualOldCorrectedMeshSymbolGramInputs432 (p:HistMomentum) where
  hJ:let O:=actualOrdinaryPoleStep S step
     (actualJSymbol O row.σout row.cdout row.outRoot p)ᴴ*
       actualJSymbol O row.σout row.cdout row.outRoot p=actualModifiedH O row.σout p
  hK:let O:=actualOrdinaryPoleStep S step
     (actualModifiedHinv O row.σout p).IsHermitian ∧
       IsUnit (actualModifiedHinv O row.σout p)
  hJd:let O:=actualOrdinaryPoleStep S step
     actualComplexSymbolDual (actualJSymbol O row.σout row.cdout row.outRoot) p=
       (actualJSymbol O row.σout row.cdout row.outRoot p)ᴴ
  hMf:∀l:HistAlias step.L,let k:=histAliasMomentum step.L p l
     let O:=actualOrdinaryPoleStep S step
     let Jo:=actualJSymbol O row.σout row.cdout row.outRoot p
     (actualOrdinaryMf S step row p l)ᴴ*actualOrdinaryMf S step row p l=
       Jo*(actualRegularTAliasDual S step p l*actualModifiedHinv S row.σfine k*
         actualRegularTAlias S step p l)*Joᴴ
  hMn:let O:=actualOrdinaryPoleStep S step
     let Jo:=actualJSymbol O row.σout row.cdout row.outRoot p
     (actualOrdinaryMn S step row p)ᴴ*actualOrdinaryMn S step row p=
       Jo*((step.κ:ℂ)⁻¹ • (histD1 p*histD1star p))*Joᴴ
  hNb:let O:=actualOrdinaryPoleStep S step
     let Jo:=actualJSymbol O row.σout row.cdout row.outRoot p
     (actualOrdinaryNbottom S step row p)ᴴ*actualOrdinaryNbottom S step row p=
       Jo*actualOrdinaryZstar S step row p*Joᴴ

def actualOldMeshP432(a:HistAlias M.val):HistMomentum:=
  fun i=>(actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M a) i:ℂ)

theorem actualOldFullCoarseBasisPair432(a b:HistAlias M.val)(v w:HistDoubledTwo)(c d:Fin 3):
    actualOldPhysicalInner432 (actualOldFullCoarseBasis432 a v c)
      (actualOldFullCoarseBasis432 b w d)=
      if a=b ∧ v=w ∧ c=d then (M.val:ℂ)^4 else 0:=by
  classical
  unfold actualOldPhysicalInner432 actualOldFullCoarseBasis432 actualOldUncutCoarseMode432
  simp only [Fintype.sum_prod_type,map_mul,map_ite,map_one,map_zero]
  simp_rw [←actualOldNativeDFT432]
  by_cases hv:v=w <;> by_cases hc:c=d
  · subst w d
    simp_rw [←mul_assoc]
    rw [show (∑x:Site M.val,∑u:HistTwo,∑j:Fin 2,∑k:Fin 3,
       star (actualOldNativeDFT432 M a x)*(if registeredDoubledFace u j=v then 1 else 0)*
       (if k=c then 1 else 0)*actualOldNativeDFT432 M b x*
       (if registeredDoubledFace u j=v then 1 else 0)*(if k=c then 1 else 0))=
       ∑x:Site M.val,star (actualOldNativeDFT432 M a x)*actualOldNativeDFT432 M b x by
       apply Finset.sum_congr rfl;intro x _
       rw [←Fintype.sum_prod_type,←Fintype.sum_equiv actualOldDoubledFaceEquiv432 _ _ (fun _=>rfl)]
       simp]
    rw [actualOldNativeDFTInner432]
    simp
  all_goals
    simp [hv,hc]
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro k _
    split_ifs <;> simp_all

variable (hMf:∀r:MidResidue step.L,ActualOldFourierSymbolReceipt432
  (restrictActualRealMomentum (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L r))))
variable (hMn:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryMn S step row)))
variable (hN:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryN S step row)))
variable (cutC:Paper.Lattice M)(hNM:N.val=step.L*M.val)

theorem actualOldPhysicalMNFinePair432(a b:HistAlias M.val)(v w:HistDoubledTwo)(c d:Fin 3):
    let L0:=actualOldUncutFlatM432 (N:=N) (M:=M) steps step row
    let A:=actualPhysicalComplexMatrixAction432 L0 (actualOldFullCoarseBasis432 a v c)
    let B0:=actualPhysicalComplexMatrixAction432 L0 (actualOldFullCoarseBasis432 b w d)
    (∑f:FC F,star (A (.inl f))*B0 (.inl f))=
      if a=b ∧ c=d then (M.val:ℂ)^4*(step.L:ℂ)^4*
        (∑l:HistAlias step.L,
          ((actualOrdinaryMf S step row (actualOldMeshP432 a) l)ᴴ*
            actualOrdinaryMf S step row (actualOldMeshP432 a) l) v w) else 0:=by
  classical
  dsimp only
  simp_rw [actualOldFullCoarseBasis432,actualOldUncutMModeRead432 steps step row hMf hMn
    cutC _ (actualPhysicalCenteredMeshInBox432 M _)]
  -- Reindex the actual face/slot/color product before summing sites.
  simp only [Fintype.sum_prod_type,map_mul,map_ite,map_one,map_zero]
  by_cases hcd:c=d
  · subst d
    simp_rw [←Finset.sum_prod_type]
    -- Finitype sum over the face/slot key, and one physical color.
    -- Per output type reduce to the exact mixed cell pair.
    rw [Finset.sum_comm]
    have hcell(u:HistDoubledTwo):=
      actualOldPhysicalMixedModePair432 S step row hNM a b u v w
    simp_rw [actualOldNativeCellMode432,actualOldMfCellAmplitude432,
      actualOldNativeDFT432,actualOldNativePeriodicWave432,
      (actualOldNativeSiteEquiv432 M).apply_symm_apply] at hcell
    simp_rw [hcell]
    by_cases hab:a=b
    · subst b
      simp [Matrix.mul_apply,Matrix.conjTranspose_apply,actualOldMeshP432,
        actualOldMfAmplitude432,Finset.mul_sum,Finset.sum_comm]
    · simp [hab]
  · simp [hcd]
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro I _
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro k _
    split_ifs <;> simp_all

theorem actualOldPhysicalMNNoisePair432(a b:HistAlias M.val)(v w:HistDoubledTwo)(c d:Fin 3):
    let L0:=actualOldUncutFlatM432 (N:=N) (M:=M) steps step row
    let A:=actualPhysicalComplexMatrixAction432 L0 (actualOldFullCoarseBasis432 a v c)
    let B0:=actualPhysicalComplexMatrixAction432 L0 (actualOldFullCoarseBasis432 b w d)
    (∑e:BC B,star (A (.inr e))*B0 (.inr e))=
      if a=b ∧ c=d then (M.val:ℂ)^4*
        (((actualOrdinaryMn S step row (actualOldMeshP432 a))ᴴ*
            actualOrdinaryMn S step row (actualOldMeshP432 a)) v w) else 0:=by
  classical
  dsimp only
  simp_rw [actualOldFullCoarseBasis432,actualOldUncutMModeRead432 steps step row hMf hMn
    cutC _ (actualPhysicalCenteredMeshInBox432 M _)]
  simp only [Fintype.sum_prod_type,map_mul,map_ite,map_one,map_zero]
  simp_rw [←actualOldNativeDFT432]
  by_cases hc:c=d
  · subst d
    -- Summing the original color delta once and separating the site wave.
    simp_rw [←mul_assoc]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,mul_one]
    rw [Finset.sum_comm]
    simp_rw [show ∀i:Fin 4,∀x:Site M.val,
      star (actualOldNativeDFT432 M a x)*star (actualOrdinaryMn S step row (actualOldMeshP432 a) i v)*
        actualOldNativeDFT432 M b x*actualOrdinaryMn S step row (actualOldMeshP432 b) i w=
      (star (actualOldNativeDFT432 M a x)*actualOldNativeDFT432 M b x)*
        (star (actualOrdinaryMn S step row (actualOldMeshP432 a) i v)*
          actualOrdinaryMn S step row (actualOldMeshP432 b) i w) by intros; ring,
      ←Finset.sum_mul,actualOldNativeDFTInner432,←Finset.mul_sum]
    by_cases hab:a=b
    · subst b; simp [Matrix.mul_apply,Matrix.conjTranspose_apply]
    · simp [hab]
  · simp [hc]
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro k _
    split_ifs <;> simp_all

theorem actualOldPhysicalMNComplementPair432(a b:HistAlias M.val)(v w:HistDoubledTwo)(c d:Fin 3):
    let K0:=actualOldUncutFlatN432 (M:=M) steps step row
    actualOldPhysicalInner432
      (actualPhysicalComplexMatrixAction432 K0 (actualOldFullCoarseBasis432 a v c))
      (actualPhysicalComplexMatrixAction432 K0 (actualOldFullCoarseBasis432 b w d))=
      if a=b ∧ c=d then (M.val:ℂ)^4*
        (((actualOrdinaryN S step row (actualOldMeshP432 a))ᴴ*
            actualOrdinaryN S step row (actualOldMeshP432 a)) v w) else 0:=by
  classical
  dsimp only
  unfold actualOldPhysicalInner432
  simp_rw [actualOldFullCoarseBasis432,actualOldUncutNModeRead432 steps step row hN
    cutC _ (actualPhysicalCenteredMeshInBox432 M _)]
  simp only [Fintype.sum_prod_type,map_mul,map_ite,map_one,map_zero]
  simp_rw [←actualOldNativeDFT432]
  by_cases hc:c=d
  · subst d
    simp_rw [←mul_assoc]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,mul_one]
    rw [Finset.sum_comm]
    simp_rw [show ∀i:HistComplement,∀x:Site M.val,
      star (actualOldNativeDFT432 M a x)*star (actualOrdinaryN S step row (actualOldMeshP432 a) i v)*
        actualOldNativeDFT432 M b x*actualOrdinaryN S step row (actualOldMeshP432 b) i w=
      (star (actualOldNativeDFT432 M a x)*actualOldNativeDFT432 M b x)*
        (star (actualOrdinaryN S step row (actualOldMeshP432 a) i v)*
          actualOrdinaryN S step row (actualOldMeshP432 b) i w) by intros; ring,
      ←Finset.sum_mul,actualOldNativeDFTInner432,←Finset.mul_sum]
    by_cases hab:a=b
    · subst b; simp [Matrix.mul_apply,Matrix.conjTranspose_apply]
    · simp [hab]
  · simp [hc]
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro k _
    split_ifs <;> simp_all

theorem actualOldPhysicalMNModeWholeGram432
    (bank:∀a:HistAlias M.val,ActualOldCorrectedMeshSymbolGramInputs432 steps step row (actualOldMeshP432 a))
    (a b:HistAlias M.val)(v w:HistDoubledTwo)(c d:Fin 3):
    let L0:=actualOldUncutFlatM432 (N:=N) (M:=M) steps step row
    let K0:=actualOldUncutFlatN432 (M:=M) steps step row
    let u:=actualOldFullCoarseBasis432 a v c
    let z:=actualOldFullCoarseBasis432 b w d
    actualOldPhysicalInner432 (actualPhysicalComplexMatrixAction432 L0 u)
      (actualPhysicalComplexMatrixAction432 L0 z)+
      actualOldPhysicalInner432 (actualPhysicalComplexMatrixAction432 K0 u)
        (actualPhysicalComplexMatrixAction432 K0 z)=actualOldPhysicalInner432 u z:=by
  dsimp only
  unfold actualOldPhysicalInner432 at ⊢
  rw [Fintype.sum_sum_type]
  rw [actualOldPhysicalMNFinePair432 steps step row hMf hMn cutC hNM,
    actualOldPhysicalMNNoisePair432 steps step row hMf hMn cutC]
  change _+actualOldPhysicalInner432 _ _=actualOldPhysicalInner432 _ _
  rw [actualOldPhysicalMNComplementPair432 steps step row hN cutC,
    actualOldFullCoarseBasisPair432]
  by_cases hab:a=b <;> by_cases hc:c=d
  · subst b d
    let G:=bank a
    have hG:=congrArg (fun A:Matrix HistDoubledTwo HistDoubledTwo ℂ=>A v w)
      (actualOrdinaryCorrectedWholeGram432 S step row (actualOldMeshP432 a)
        G.hJ G.hK G.hJd G.hMf G.hMn G.hNb)
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,
      Matrix.one_apply] at hG
    simp
    rw [←mul_add,←mul_add,hG]
    by_cases hv:v=w <;> simp [hv]
  all_goals simp [hab,hc]


end
end Step17Source.Occupied.Marked
