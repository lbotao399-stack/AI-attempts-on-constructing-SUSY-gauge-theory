import ActualOldFiniteDQBankWeakCompletionRebound432
import ActualOldPhysicalBankJetWeakBounds432
import ActualOldFiniteConnectorDQFlatReadRebound432
/-! Original actual direct physical DQ weak-to-flat comparison. All
finite bank supports and velocity reads are literal original stored
paths. Tolerance chosen before physical period, fixed finite I,L,J and
roster member choices. No arbitrary physical derivative coefficient. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 3000000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
theorem actualOldFiniteDQPhysicalWeakCompletion432
    (hL:0<L)(r0:I)(member:ActualFirstVariableOffsetChoice L J→I)(K:ℕ)(B ε:ℝ)(hB:0≤B)(hε:0<ε)(color:Fin 3):
    ∃δ:ℝ,0<δ∧∀(N:ℕ+)[NeZero N.val],∀(D:ActualFirstProtectedBondRecord432 N (I:=I) L J),
      D.r0=r0→D.member=member→∀(U:Config N.val)(b:ActualFrameInput N.val)(α:ℝ),0≤α→
      (K:ℝ)*α<δ→(K:ℝ)^2*B*α<δ→‖D.zL‖<δ→‖D.zR‖<δ→
      (∀e,‖actualOldPhysicalLieInput432 b e‖≤B)→
      (∀i j o,(actualOldPhysicalBasedClosedPath432 D.lift D.σL i j o).length≤K)→
      (∀i j o,(actualOldPhysicalBasedClosedPath432 D.lift D.σR i j o).length≤K)→
      (∀d i,(actualOldFiniteConnectorPathRoute432 D d i).length≤K)→
      (∀i j o,∀e∈actualOldJetStoredReads432 D.rootL
        (actualOldPhysicalBasedClosedPath432 D.lift D.σL i j o),
        ‖fundamental (U e)-(1:Mat2)‖≤α ∧ ‖fundamental ((U e)⁻¹)-(1:Mat2)‖≤α)→
      (∀i j o,∀e∈actualOldJetStoredReads432 D.rootR
        (actualOldPhysicalBasedClosedPath432 D.lift D.σR i j o),
        ‖fundamental (U e)-(1:Mat2)‖≤α ∧ ‖fundamental ((U e)⁻¹)-(1:Mat2)‖≤α)→
      (∀d i,∀e∈actualOldJetStoredReads432 (actualOldFiniteConnectorPathStart432 D d i)
        (actualOldFiniteConnectorPathRoute432 D d i),
        ‖fundamental (U e)-(1:Mat2)‖≤α ∧ ‖fundamental ((U e)⁻¹)-(1:Mat2)‖≤α)→
      (actualFirstProtectedConnectorMean432 U D.rootL D.rootR D.lift D.σL D.σR
        0 D.zL D.zR D.r0 L J D.axis D.member≠0)→
      |actualOldDirectProtectedColor432 N U D b color-
        actualFirstRecordRootedBondLinear432 D (fun e=>b (e,color))|<ε:=by
  let M:ℝ:=(K:ℝ)*B
  have hM:0≤M:=by positivity
  obtain ⟨δ,hδ,hProp⟩:=actualOldFiniteDQBankWeakCompletion432 hL r0 member M ε hM hε color
  refine ⟨δ,hδ,?_⟩
  intro N inst D hr hm U b α hα hα1 hα2 hzL hzR hX hLL hLR hLC hRL hRR hRC hn
  obtain ⟨hAL,hBL,hBL0⟩:=actualOldPhysicalBasedBankJetWeakBounds432 U D.rootL D.lift D.σL b K B α hB hα hX hLL hRL
  obtain ⟨hAR,hBR,hBR0⟩:=actualOldPhysicalBasedBankJetWeakBounds432 U D.rootR D.lift D.σR b K B α hB hα hX hLR hRR
  obtain ⟨hPV,hPJ,hPJ0⟩:=actualOldFiniteConnectorBankJetWeakBounds432 D U b K B α hB hα hX hLC hRC
  have he:=actualOldFiniteConnectorDQPhysical432 N U D b color hn
  have h0:=actualOldFiniteConnectorDQFlatRead432 N hL D b color
  rw [hr,hm] at he h0
  rw [he,←h0]
  exact hProp _ _ _ _ _ _ _ _ _ _ _ (hAL.trans_lt hα1) (hAR.trans_lt hα1)
    (hBL.trans_lt hα2) (hBR.trans_lt hα2) hzL hzR (hPV.trans_lt hα1) (hPJ.trans_lt hα2)
    hBL0 hBR0 hPJ0
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFiniteDQPhysicalWeakCompletion432
