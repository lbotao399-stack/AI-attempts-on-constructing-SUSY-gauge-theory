import ActualOldUncutPhysicalLinearModeExpansion432

/-! Full actual original old uncut physical M0ᵀe0=e0c:
all native coarse mode tests, true corrected centered row, true
old rooted predictor, arbitrary A,B. Only actual Fourier and
corrected symbol receipts retained. No abstract physical hTransfer.
No selected/window isometry claim. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualNativeSignedRootedPredictor851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val

theorem actualOldPhysicalTransposeRightPair432{X Y:Type}[Fintype X][Fintype Y]
    (L:Matrix X Y ℝ)(u:Y→ℂ)(v:X→ℝ):
    actualOldPhysicalInner432 (actualPhysicalComplexMatrixAction432 L u) (fun i=>(v i:ℂ))=
      actualOldPhysicalInner432 u (fun j=>((L.transpose*ᵥv) j:ℂ)):=by
  unfold actualOldPhysicalInner432 actualPhysicalComplexMatrixAction432
  simp_rw [map_sum,map_mul,Complex.star_def,Complex.conj_ofReal,Finset.sum_mul,
    Matrix.mulVec,dotProduct,Matrix.transpose_apply,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem actualOldPhysicalBasisVectorInject432(D:CC C→ℝ)
    (h:∀a:actualOldFullCoarseModeIndex432 M,
      actualOldPhysicalInner432 (actualOldFullCoarseBasisMode432 a) (fun i=>(D i:ℂ))=0):
    D=0:=by
  classical
  funext x
  have hz:(∑a:actualOldFullCoarseModeIndex432 M,actualOldFullCoarseBasisMode432 a x*
    (∑i:CC C,star (actualOldFullCoarseBasisMode432 a i)*(D i:ℂ)))=0:=by
    simp_rw [←actualOldPhysicalInner432,h,mul_zero,Finset.sum_const_zero]
  simp_rw [Finset.mul_sum,←mul_assoc] at hz
  rw [Finset.sum_comm] at hz
  simp_rw [←Finset.sum_mul,actualOldFullCoarseBasisKernel432] at hz
  have hM:(M.val:ℂ)≠0:=by exact_mod_cast M.pos.ne'
  have he:(M.val:ℂ)^4*(D x:ℂ)=0:=by simpa using hz
  have hD:(D x:ℂ)=0:=(mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hM)
  exact_mod_cast hD

variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "S" => actualOldDiagonalHistory432 steps
local notation "O" => actualOrdinaryPoleStep S step
variable (hNM:N.val=step.L*M.val)(hodd:step.L%2=1)(hκ:0<step.κ)
variable (hMf:∀r:MidResidue step.L,ActualOldFourierSymbolReceipt432
  (restrictActualRealMomentum (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L r))))
variable (hMn:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryMn S step row)))
variable (hellF:ActualOldFourierSymbolReceipt432
  (restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot)))
variable (hellC:ActualOldFourierSymbolReceipt432
  (restrictActualRealMomentum (actualEllSymbol O row.σout row.cdout row.outRoot)))
variable (bank:∀a:HistAlias M.val,ActualOldMeshLinearTransferInputs432 steps step row a)
variable (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
variable (σ:Paper.Lattice M→FrameOrder)
variable (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
  lift x=actualFirstVariableOffset step.L step.J d)
variable (read:ActualOrdinaryJointPatchRead432 step
  (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)

theorem actualOldUncutCenteredPhysicalLinearPair432
    (A:FirstStationaryPotential N)(B0:FirstStationaryPotential M)
    (a:HistAlias M.val)(v:HistDoubledTwo)(c:Fin 3):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    let e:=actualOldUncutCenteredFlatFineLinear432 steps step row data cutF cutC A B0
    let E:=actualOldUncutCenteredFlatCoarseLinear432 steps step row cutC B0
    let L:=actualOldUncutFlatM432 (N:=N) (M:=M) steps step row
    actualOldPhysicalInner432 (actualPhysicalComplexMatrixAction432 L
      (actualOldFullCoarseBasis432 a v c)) (fun i=>(e i:ℂ))=
      actualOldPhysicalInner432 (actualOldFullCoarseBasis432 a v c) (fun i=>(E i:ℂ)):=by
  dsimp only
  unfold actualOldPhysicalInner432
  rw [Fintype.sum_sum_type]
  simp_rw [actualOldFineCenteredE1ModeExpansion432 steps step row hNM hodd
      _ cutF cutC A B0 hellF,
    actualOldCoarseCenteredNoiseModeExpansion432 steps step row hNM hodd cutC cutF lift r0 σ hcover read A B0,
    actualOldCoarseCenteredE1ModeExpansion432 steps step row cutC B0 hellC]
  simp_rw [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s:=(Finset.univ:Finset (FC F)))]
  simp_rw [Finset.sum_comm (s:=(Finset.univ:Finset (BC B)))]
  simp_rw [Finset.sum_comm (s:=(Finset.univ:Finset (CC C)))]
  simp_rw [actualOldPhysicalOneAliasTransfer432 steps step row hMf hMn cutC hNM hodd hκ bank]
  simp_rw [actualOldNoiseGradientModeKilled432 steps step row hMf hMn cutC hκ bank]
  simp only [Finset.sum_const_zero,sub_zero]
  -- Remaining B row is the exact noise-to-coarse J receiver.
  have hB(b:HistAlias M.val):=
    actualOldPhysicalNoiseToCoarseE1Mode432 (N:=N) steps step row hMf hMn cutC hκ
      (fun a=>(bank a).hD) (fun a=>(bank a).hJo) a b v c (actualOldCoarsePotentialAmp432 B0 b)
  unfold actualOldPhysicalInner432 at hB
  simp_rw [hB]
  abel

theorem actualOldUncutCenteredPhysicalLinearTransfer432
    (A:FirstStationaryPotential N)(B0:FirstStationaryPotential M):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    let e:=actualOldUncutCenteredFlatFineLinear432 steps step row data cutF cutC A B0
    let E:=actualOldUncutCenteredFlatCoarseLinear432 steps step row cutC B0
    let L:=actualOldUncutFlatM432 (N:=N) (M:=M) steps step row
    L.transpose *ᵥ e=E:=by
  dsimp only
  apply sub_eq_zero.mp
  apply actualOldPhysicalBasisVectorInject432
  intro a
  obtain ⟨am,av,ac⟩:=a
  have h:=actualOldUncutCenteredPhysicalLinearPair432 steps step row hNM hodd hκ hMf hMn
    hellF hellC bank cutC cutF lift r0 σ hcover read A B0 am av ac
  rw [actualOldPhysicalTransposeRightPair432] at h
  unfold actualOldPhysicalInner432 at *
  simp only [actualOldFullCoarseBasisMode432,Pi.sub_apply,Complex.ofReal_sub,mul_sub,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr h

end
end Step17Source.Occupied.Marked
