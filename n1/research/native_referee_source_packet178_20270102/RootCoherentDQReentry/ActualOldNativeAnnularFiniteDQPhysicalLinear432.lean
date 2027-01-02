import ActualOldNativeAnnularDQBankLinearThin432
import ActualOldPhysicalBankJetWeakBounds432
import ActualOldFiniteConnectorDQFlatRead432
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
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 3000000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
theorem actualOldNativeAnnularFiniteDQPhysicalLinear432
    (hL:0<L)(r0:I)(member:ActualFirstVariableOffsetChoice L J→I)(K:ℕ)(B Zcap:ℝ)(hB:0≤B)(hZ:0≤Zcap)(color:Fin 3):
    ∃r C:ℝ,0<r∧0≤C∧∀(N:ℕ+)[NeZero N.val],∀(D:ActualFirstProtectedBondRecord432 N (I:=I) L J),
      D.r0=r0→D.member=member→∀(U:Config N.val)(b:ActualFrameInput N.val)(α:ℝ),0≤α→
      α≤r→‖D.zL‖≤Zcap*α→‖D.zR‖≤Zcap*α→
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
        actualFirstRecordRootedBondLinear432 D (fun e=>b (e,color))|≤C*α:=by
  let M:ℝ:=(K:ℝ)*B
  let A:ℝ:=1+(K:ℝ)+(K:ℝ)^2*B+Zcap
  have hM:0≤M:=by positivity
  have hA:0<A:=by unfold A;positivity
  obtain ⟨r,C,hr,hC,hProp⟩:=actualOldNativeAnnularDQBankLinearThin432 hL r0 member M hM color
  refine ⟨r/A,C*A,div_pos hr hA,mul_nonneg hC hA.le,?_⟩
  intro N inst D hr0 hm U b α hα hαr hzL hzR hX hLL hLR hLC hRL hRR hRC hn
  let s:=A*α
  have hs:0≤s:=by unfold s;positivity
  have hsr:s≤r:=by
    have hh:α*A≤r:=(le_div_iff₀ hA).mp hαr
    simpa [s,mul_comm] using hh
  have hK1:(K:ℝ)*α≤s:=by unfold s A;nlinarith [mul_nonneg (sq_nonneg (K:ℝ)) hB,mul_nonneg hZ hα,mul_nonneg (mul_nonneg (sq_nonneg (K:ℝ)) hB) hα]
  have hK2:(K:ℝ)^2*B*α≤s:=by unfold s A;nlinarith [mul_nonneg (Nat.cast_nonneg K : (0:ℝ)≤K) hα,mul_nonneg hZ hα]
  have hz:Zcap*α≤s:=by unfold s A;nlinarith [mul_nonneg (Nat.cast_nonneg K : (0:ℝ)≤K) hα,mul_nonneg (mul_nonneg (sq_nonneg (K:ℝ)) hB) hα]
  obtain ⟨hAL,hBL,hBL0⟩:=actualOldPhysicalBasedBankJetWeakBounds432 U D.rootL D.lift D.σL b K B α hB hα hX hLL hRL
  obtain ⟨hAR,hBR,hBR0⟩:=actualOldPhysicalBasedBankJetWeakBounds432 U D.rootR D.lift D.σR b K B α hB hα hX hLR hRR
  obtain ⟨hPV,hPJ,hPJ0⟩:=actualOldFiniteConnectorBankJetWeakBounds432 D U b K B α hB hα hX hLC hRC
  have he:=actualOldFiniteConnectorDQPhysical432 N U D b color hn
  have h0:=actualOldFiniteConnectorDQFlatRead432 N hL D b color
  rw [hr0,hm] at he h0
  rw [he,←h0]
  have hh:=hProp s hs hsr _ _ _ _ _ _ _ _ _ _ _ (hAL.trans hK1) (hAR.trans hK1)
    (hBL.trans hK2) (hBR.trans hK2) (hzL.trans hz) (hzR.trans hz) (hPV.trans hK1) (hPJ.trans hK2)
    hBL0 hBR0 hPJ0
  simpa [s,mul_assoc] using hh
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeAnnularFiniteDQPhysicalLinear432
