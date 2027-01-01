import ActualOldUncutCenteredModeSuperpositionUnified432
import ActualOldPhysicalBasisMatrixInjectCoreUnified432

/-! Exact literal full native physical M transpose on the
centered complete linear modes. Actual basis kernel and finite
transpose reindex, no abstract injectivity/source transfer.
The actual raw rooted-Q/Fourier expansions still bind this
mode bank to the full original physical affine source separately. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSixPhysicalRows851
noncomputable section
open scoped BigOperators Matrix
set_option maxHeartbeats 1000000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val

theorem actualOldPhysicalComplexTransposeRightPair432 {X Y:Type}[Fintype X][Fintype Y]
    (L:Matrix X Y ℝ)(u:Y→ℂ)(v:X→ℂ):
    actualOldPhysicalInner432 (actualOldPhysicalComplexAction432 L u) v=
      actualOldPhysicalInner432 u (actualOldPhysicalComplexAction432 L.transpose v):=by
  unfold actualOldPhysicalInner432 actualOldPhysicalComplexAction432
  have hr (i:X)(j:Y):star (L i j:ℂ)=(L i j:ℂ):=Complex.conj_ofReal _
  simp only [star_sum,star_mul',hr,Finset.sum_mul,Matrix.transpose_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem actualOldPhysicalComplexVectorInject432(D:CC C→ℂ)
    (h:∀a:actualOldFullCoarseModeIndex432 M,
      actualOldPhysicalInner432 (actualOldFullCoarseBasisMode432 a) D=0):
    D=0:=by
  classical
  funext x
  have hz:(∑a:actualOldFullCoarseModeIndex432 M,actualOldFullCoarseBasisMode432 a x*
    (∑i:CC C,star (actualOldFullCoarseBasisMode432 a i)*D i))=0:=by
    simp only [show ∀a, (∑i:CC C,star (actualOldFullCoarseBasisMode432 a i)*D i)=0 from h,mul_zero,Finset.sum_const_zero]
  simp_rw [Finset.mul_sum,←mul_assoc] at hz
  rw [Finset.sum_comm] at hz
  simp_rw [←Finset.sum_mul,actualOldFullCoarseBasisKernel432] at hz
  have hM:(M.val:ℂ)≠0:=by exact_mod_cast M.pos.ne'
  have he:(M.val:ℂ)^4*D x=0:=by simpa using hz
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hM)

theorem actualOldCompleteCenteredModeTransfer432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hMf:∀r:MidResidue step.L,ActualOldFourierSymbolReceipt432
      (restrictActualRealMomentum (actualOrdinaryMfCell (actualOldDiagonalHistory432 steps) step row (actualCenteredMidResidue step.L r))))
    (hMn:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryMn (actualOldDiagonalHistory432 steps) step row)))
    (hNM:N.val=step.L*M.val)(hodd:step.L%2=1)(hκ:0<step.κ)
    (bank:∀a:HistAlias M.val,ActualOldMeshLinearTransferInputs432 steps step row a)
    (A:HistAlias M.val→HistAlias step.L→Fin 4×Fin 3→ℂ)
    (B0:HistAlias M.val→Fin 4×Fin 3→ℂ)
    (γ:HistAlias M.val→Fin 3→ℂ):
    let e:InputRow F B→ℂ:=fun r=>match r with
      | .inl f=>actualOldCompleteFineLinearModes432 steps step row A f
      | .inr q=>actualOldCompleteNoiseLinearModes432 step A B0 γ q
    let E:=actualOldCompleteCoarseLinearModes432 steps step row B0
    actualOldPhysicalComplexAction432
      (actualOldUncutFlatM432 (N:=N) (M:=M) steps step row).transpose e=E:=by
  dsimp only
  apply sub_eq_zero.mp
  apply actualOldPhysicalComplexVectorInject432
  intro a
  obtain ⟨am,av,ac⟩:=a
  have h:=actualOldCompleteCenteredModePair432 (N:=N) steps step row hMf hMn hNM hodd hκ bank
    A B0 γ am av ac
  dsimp only at h
  rw [actualOldPhysicalComplexTransposeRightPair432] at h
  unfold actualOldFullCoarseBasisMode432 actualOldPhysicalInner432
  simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr h

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldCompleteCenteredModeTransfer432
