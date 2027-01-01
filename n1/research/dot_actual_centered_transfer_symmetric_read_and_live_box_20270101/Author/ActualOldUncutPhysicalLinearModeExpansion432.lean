import ActualOldUncutPhysicalOneAliasTransfer432

/-! Literal complete physical Fourier decomposition of the actual old
uncut centered E1 row, on arbitrary A,B. Rooted Q remains the exact
same predictor: only its known gradient difference is written
as a separate coarse Fourier term. No hTransfer. -/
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
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "S" => actualOldDiagonalHistory432 steps
local notation "O" => actualOrdinaryPoleStep S step
variable (hNM:N.val=step.L*M.val)(hodd:step.L%2=1)

def actualOldFinePotentialAmp432 (A:FirstStationaryPotential N)(a:HistAlias M.val)
    (l:HistAlias step.L)(i:Fin 4×Fin 3):ℂ:=
  actualA0FineFourierAmplitude432 step hNM (fun e=>(A e:ℂ)) a l i.1 i.2

def actualOldCoarsePotentialAmp432 (A:FirstStationaryPotential M)(a:HistAlias M.val)
    (i:Fin 4×Fin 3):ℂ:=
  actualA0CoarseFourierAmplitude432 M (fun e=>(A e:ℂ)) a i.1 i.2

def actualOldCoarseScalarAmp432 (φ:Paper.Lattice M→Fin 3→ℝ)(a:HistAlias M.val)(c:Fin 3):ℂ:=
  actualA0CoarseScalarFourierAmplitude432 M (fun x=>(φ x c:ℂ)) a

theorem actualOldComplexCurlFiniteSum432{P:ℕ+}{J:Type}[Fintype J]
    (A:J→actualPhysicalComplexPotential432 P)(e:Paper.Lattice P×HistTwo×Fin 3):
    actualOrdinaryComplexF1432 (fun r=>∑j:J,A j r) e=
      ∑j:J,actualOrdinaryComplexF1432 (A j) e:=by
  unfold actualOrdinaryComplexF1432
  simp [Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem actualOldFineCenteredE1ModeExpansion432
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(A:FirstStationaryPotential N)(B0:FirstStationaryPotential M)
    (hell:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum
      (actualEllSymbol S row.σfine row.cdfine row.fineRoot)))(f:FC F):
    (actualOldUncutCenteredFlatFineLinear432 steps step row data cutF cutC A B0 (.inl f):ℂ)=
      ∑a:HistAlias M.val,∑l:HistAlias step.L,actualOldFineLinearAliasRow432 (N:=N)
        steps step row a l (actualOldFinePotentialAmp432 step hNM A a l) f:=by
  rw [actualOldCenteredFineE1JRead432 steps step row data cutF cutC A B0 hell]
  simp_rw [←actualOrdinaryComplexF1RealRead432]
  have ha:(fun e=>(A e:ℂ))=fun e=>∑a:HistAlias M.val,∑l:HistAlias step.L,
    actualA0AllFineWave432 step a l e.1.1*actualOldFinePotentialAmp432 step hNM A a l (e.1.2,e.2):=by
    funext e
    exact actualA0FullFineTestDecomposition432 step hNM hodd _ e
  rw [ha]
  simp_rw [actualOldComplexCurlFiniteSum432,actualOldPhysicalJCurvatureFiniteSum432]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro l _
  unfold actualA0AllFineWave432
  simp_rw [actualOldCenteredFineCurlWaveRead432]
  have hm:actualPhysicalMeshMomentum432 N
      (actualOldFineAliasIndex432 (M:=M) step.L (actualPhysicalCenteredMeshIndex432 M a) l)∈physicalMomentumBox:=
    actualA0FineMeshInBox432 step hNM hodd _ (actualPhysicalCenteredMeshInBox432 M a) l
  rw [actualOldPhysicalJCurvatureMode432 S row.σfine row.cdfine row.fineRoot hell cutF _ hm]
  unfold actualOldFineLinearAliasRow432 actualOldFineJAmplitude432
  have hp:∀i:Fin 4,(actualPhysicalMeshMomentum432 N
    (actualOldFineAliasIndex432 (M:=M) step.L (actualPhysicalCenteredMeshIndex432 M a) l) i:ℂ)=
      histAliasMomentum step.L (actualOldMeshP432 a) l i:=
    actualOldFineAliasMomentum432 step.L step.hL hNM _ l
  simp_rw [hp]
  simp [Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul,Finset.sum_comm,mul_assoc]

theorem actualOldCoarseCenteredE1ModeExpansion432
    (cutC:Paper.Lattice M)(B0:FirstStationaryPotential M)
    (hell:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum
      (actualEllSymbol O row.σout row.cdout row.outRoot)))(f:CC C):
    (actualOldUncutCenteredFlatCoarseLinear432 steps step row cutC B0 f:ℂ)=
      ∑a:HistAlias M.val,actualOldCoarseLinearJMode432 steps step row a
        (actualOldCoarsePotentialAmp432 B0 a) f:=by
  rw [actualOldCenteredCoarseE1JRead432 steps step row cutC B0]
  simp_rw [←actualOrdinaryComplexF1RealRead432]
  have hb:(fun e=>(B0 e:ℂ))=fun e=>∑a:HistAlias M.val,
    actualPhysicalCenteredMeshWave432 M (actualPhysicalCenteredMeshIndex432 M a) 0 e.1.1*
      actualOldCoarsePotentialAmp432 B0 a (e.1.2,e.2):=by
    funext e; exact actualA0FullCoarseDecomposition432 _ e
  rw [hb]
  simp_rw [actualOldComplexCurlFiniteSum432,actualOldPhysicalJCurvatureFiniteSum432]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [actualOldCenteredCoarseCurlWaveRead432]
  rw [actualOldPhysicalJCurvatureMode432 O row.σout row.cdout row.outRoot hell cutC _
    (actualPhysicalCenteredMeshInBox432 M a)]
  unfold actualOldCoarseLinearJMode432 actualOldCoarseJAmplitude432 actualOldNativeDFT432
  simp [actualOldMeshP432,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul,Finset.sum_comm,mul_assoc]

theorem actualOldCoarseCenteredNoiseModeExpansion432
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (A:FirstStationaryPotential N)(B0:FirstStationaryPotential M)(e:BC B):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    let φ:=actualOrdinaryJointCenter1_432 step data cutF read A
    (actualOldUncutCenteredFlatFineLinear432 steps step row data cutF cutC A B0 (.inr e):ℂ)=
      (∑a:HistAlias M.val,actualOldCoarseLinearNoiseMode432 step a
        (actualOldCoarsePotentialAmp432 B0 a) e)-
      (∑a:HistAlias M.val,∑l:HistAlias step.L,
        actualOldCoarseLinearNoiseMode432 step a
          (fun i=>actualOldCenteredStraightAliasAmp432 step a l
            (actualOldFinePotentialAmp432 step hNM A a l) i.1 i.2) e)-
      (∑a:HistAlias M.val,actualOldCoarseLinearNoiseMode432 step a
        (fun i=>histQ (actualOldMeshP432 a) i.1*actualOldCoarseScalarAmp432 φ a i.2) e):=by
  dsimp only
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  let φ:=actualOrdinaryJointCenter1_432 step data cutF read A
  unfold actualOldUncutCenteredFlatFineLinear432 actualOldOrdinaryStationaryReferenceE1
    actualOrdinaryStationaryNoise1
  rw [actualOldRootedStraightGradient432 step hNM cutC cutF lift r0 σ hcover read A]
  push_cast
  rw [←actualOrdinaryComplexStraightQ1Real432]
  let y:=actualCenteredCoarseCoord M cutC (siteEquiv M cutC e.1.1)
  let v:ActualStationaryLink M×Fin 3:=((y,e.1.2),e.2)
  have hb:(B0 v:ℂ)=∑a:HistAlias M.val,actualPhysicalCenteredMeshWave432 M
      (actualPhysicalCenteredMeshIndex432 M a) 0 y*actualOldCoarsePotentialAmp432 B0 a (e.1.2,e.2):=
    actualA0FullCoarseDecomposition432 _ v
  have ha:(fun i=>(A i:ℂ))=fun i=>∑a:HistAlias M.val,∑l:HistAlias step.L,
      actualA0AllFineWave432 step a l i.1.1*actualOldFinePotentialAmp432 step hNM A a l (i.1.2,i.2):=by
    funext i;exact actualA0FullFineTestDecomposition432 step hNM hodd _ i
  have hq:actualOrdinaryComplexStraightQ1432 step data cutF (fun i=>(A i:ℂ)) v=
      ∑a:HistAlias M.val,∑l:HistAlias step.L,
        actualPhysicalCenteredMeshWave432 M (actualPhysicalCenteredMeshIndex432 M a) 0 y*
          actualOldCenteredStraightAliasAmp432 step a l (actualOldFinePotentialAmp432 step hNM A a l)
            e.1.2 e.2:=by
    rw [ha]
    simp_rw [actualOrdinaryComplexStraightQ1FiniteSum432]
    unfold actualA0AllFineWave432
    simp_rw [actualOrdinaryComplexStraightQ1Mesh432 step hNM cutC cutF lift r0 σ hcover,
      actualA0CoarseAliasWave432,actualPhysicalFineComplexMomentumAlias432 step hNM]
    rfl
  have hg:(actualOldCenteredGradient432 φ v:ℂ)=∑a:HistAlias M.val,
    actualPhysicalCenteredMeshWave432 M (actualPhysicalCenteredMeshIndex432 M a) 0 y*
      (histQ (actualOldMeshP432 a) e.1.2*actualOldCoarseScalarAmp432 φ a e.2):=by
    unfold actualOldCenteredGradient432
    push_cast
    rw [actualA0CoarseFrameDecomposition432 (fun z=>(φ z.1 z.2:ℂ)),
      actualA0CoarseFrameDecomposition432 (fun z=>(φ z.1 z.2:ℂ)),←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [actualPhysicalMeshPositiveStep432]
    unfold histQ actualOldMeshP432 actualOldCoarseScalarAmp432
    ring
  rw [hb,hq,hg]
  simp_rw [actualOldCenteredCoarseWaveRead432]
  unfold actualOldCoarseLinearNoiseMode432 actualOldNativeDFT432
  simp [mul_sub,Finset.mul_sum,mul_assoc]

end
end Step17Source.Occupied.Marked
