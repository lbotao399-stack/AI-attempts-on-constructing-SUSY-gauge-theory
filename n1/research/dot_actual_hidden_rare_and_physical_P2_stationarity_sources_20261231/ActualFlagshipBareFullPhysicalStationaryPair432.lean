import ActualFlagshipBareFullDirectA0Pair432
import ActualOrdinaryPhysicalCoarseNoisePair432

/-! Literal actual full ordinary-only physical uncut stationary P2
pair derived from actual direct and actual coarse noise rows.
Every actual coarse B and physical fine/frame test decomposed
by the genuine finite DFT; one physical scalar source B. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualA0PhysicalNoiseFiberPair432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (B:ActualStationaryLink M×Fin 3→ℂ)
    (V:ActualStationaryLink N×Fin 3→ℂ)(χ:Paper.Lattice M×Fin 3→ℂ)
    (a:HistAlias M.val)(c:Fin 3):ℂ:=
  let p:HistMomentum:=fun i=>(actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M a) i:ℂ)
  let b:=fun i=>actualA0CoarseFourierAmplitude432 M B a i c
  let v:=fun l i=>actualA0FineFourierAmplitude432 step hNM V a l i c
  let t:=actualA0CoarseScalarFourierAmplitude432 M (fun y=>χ (y,c)) a
  (step.κ:ℂ)*∑i:Fin 4,star
    ((∑l:HistAlias step.L,histFilter step.L step.J (histAliasMomentum step.L p l) i*
      v l i)-histQ p i*t)*actualA0CoarseResidual432 S step p b i

theorem actualFlagshipBareFullNoiseA0Pair432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (B:ActualStationaryLink M×Fin 3→ℂ)(V:ActualStationaryLink N×Fin 3→ℂ)
    (χ:Paper.Lattice M×Fin 3→ℂ):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryPhysicalComplexNoisePair432 step data cutF V
      (actualFlagshipBareComplexA0432 steps step B) χ 0 B=
      (M.val:ℂ)^4*(∑a:HistAlias M.val,∑c:Fin 3,
        actualA0PhysicalNoiseFiberPair432 (actualOrdinaryBareDiagonalHistory432 steps)
          step hNM B V χ a c):=by
  dsimp only
  let S:=actualOrdinaryBareDiagonalHistory432 steps
  let U:=fun a l (i:Fin 4×Fin 3)=>actualA0FineFourierAmplitude432 step hNM V a l i.1 i.2
  let W:=fun a l (i:Fin 4×Fin 3)=>actualA0FineAliasAmplitude432 S step
    (actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M a))
    (fun j=>actualA0CoarseFourierAmplitude432 M B a j.1 j.2) l i.1 i.2
  let X:=fun a c=>actualA0CoarseScalarFourierAmplitude432 M (fun y=>χ (y,c)) a
  let Y:HistAlias M.val→Fin 3→ℂ:=0
  let C:=fun a (i:Fin 4×Fin 3)=>actualA0CoarseFourierAmplitude432 M B a i.1 i.2
  have hV:V=actualPhysicalFineModeSum432 step U:=by
    funext e
    exact actualA0FullFineTestDecomposition432 step hNM hOdd' V e
  have hW:actualFlagshipBareComplexA0432 steps step B=actualPhysicalFineModeSum432 step W:=by
    funext e
    exact actualFlagshipBareA0FullFineDecomposition432 steps step hNM hL hOdd hκ hL' hOdd' hJ hκ' B e
  have hχ:χ=actualPhysicalCoarseFrameModeSum432 X:=by
    funext e
    exact actualA0CoarseFrameDecomposition432 χ e
  have hY:(0:ActualPhysicalComplexCoarseFrame432 M)=actualPhysicalCoarseFrameModeSum432 Y:=by
    funext e
    simp [actualPhysicalCoarseFrameModeSum432,Y]
  have hB:B=actualPhysicalCoarsePotentialModeSum432 C:=by
    funext e
    exact actualA0FullCoarseDecomposition432 B e
  conv_lhs =>
    rw [hV,hW,hχ,hY,hB]
    rw [actualOrdinaryPhysicalCoarseNoisePairOnModes432 step hNM cutC cutF lift r0 σ hcover]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  unfold actualA0PhysicalNoiseFiberPair432 actualA0CoarseResidual432
    actualPhysicalCoarseResidualAmplitude432 U W X Y C actualA0FineAliasAmplitude432 actualA0AliasVector432 S
  simp only [Pi.zero_apply,mul_zero,sub_zero]

theorem actualA0PhysicalFiberPairSplit432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (B:ActualStationaryLink M×Fin 3→ℂ)
    (V:ActualStationaryLink N×Fin 3→ℂ)(χ:Paper.Lattice M×Fin 3→ℂ)
    (a:HistAlias M.val)(c:Fin 3):
    actualA0PhysicalDirectFiberPair432 S step hNM B V a c+
      actualA0PhysicalNoiseFiberPair432 S step hNM B V χ a c=
    actualA0PhysicalFiberPair432 S step hNM B V χ a c:=by
  let p:HistMomentum:=fun i=>(actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M a) i:ℂ)
  let b:=fun i=>actualA0CoarseFourierAmplitude432 M B a i c
  let v:=fun l i=>actualA0FineFourierAmplitude432 step hNM V a l i c
  let t:=actualA0CoarseScalarFourierAmplitude432 M (fun y=>χ (y,c)) a
  let F:=fun l i=>histFilter step.L step.J (histAliasMomentum step.L p l) i
  let Fs:=fun l i=>histFilterStar step.L step.J (histAliasMomentum step.L p l) i
  let K:=fun l i=>(step.L:ℂ)^4*(∑r:Fin 4,
    actualHistCurvatureK432 S (histAliasMomentum step.L p l) i r*
      actualA0AliasVector432 S step p b l r)
  let R:=actualA0CoarseResidual432 S step p b
  have hp:=actualA0PhysicalBoxReal432 _ (actualPhysicalCenteredMeshInBox432 M a)
  have hFs (l:HistAlias step.L)(i:Fin 4):star (F l i)=Fs l i:=
    (actualHistFilterConj432 step.L step.J _ (fun j=>
      (actualHistoryAliasRealCube432 step.L step.hL p hp l j).1) i).symm
  have hq (i:Fin 4):star (histQ p i)=histQstar p i:=
    (actualHistQStarReal432 p (fun j=>(hp j).1) i).symm
  change (∑l:HistAlias step.L,∑i:Fin 4,star (v l i)*K l i)+
    (step.κ:ℂ)*∑i:Fin 4,star ((∑l:HistAlias step.L,F l i*v l i)-histQ p i*t)*R i=
    (∑l:HistAlias step.L,∑i:Fin 4,star (v l i)*
      (K l i+(step.κ:ℂ)*Fs l i*R i))-
      star t*((step.κ:ℂ)*∑i:Fin 4,histQstar p i*R i)
  have he:(step.κ:ℂ)*∑i:Fin 4,star ((∑l:HistAlias step.L,F l i*v l i)-histQ p i*t)*R i=
      (∑l:HistAlias step.L,∑i:Fin 4,star (v l i)*((step.κ:ℂ)*Fs l i*R i))-
        star t*((step.κ:ℂ)*∑i:Fin 4,histQstar p i*R i):=by
    simp_rw [map_sub,map_sum,map_mul,hFs,hq,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,
      mul_sub,Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro i _
      ring
    · apply Finset.sum_congr rfl
      intro i _
      ring
  rw [he]
  simp_rw [mul_add,Finset.sum_add_distrib]
  ring

theorem actualFlagshipBareFullPhysicalStationaryPair432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualBareUniformRowChoice432 J κmin row)
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ':0<step.J)(hκ':0<step.κ)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (B:ActualStationaryLink M×Fin 3→ℂ)(V:ActualStationaryLink N×Fin 3→ℂ)
    (χ:Paper.Lattice M×Fin 3→ℂ):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualFlagshipBareDirectPhysicalPair432 steps row (fun _=>(((step.L-1)/2:ℕ):ZMod N.val))
      V (actualFlagshipBareComplexA0432 steps step B)+
    actualOrdinaryPhysicalComplexNoisePair432 step data cutF V
      (actualFlagshipBareComplexA0432 steps step B) χ 0 B=0:=by
  dsimp only
  have hL:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega
  have hOdd:∀s∈steps,s.L%2=1:=fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).1
  have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  rw [actualFlagshipBareFullDirectA0Pair432 J steps hA hJ κmin hmin hκ row hRow
    step hNM hL' hOdd' hJ' hκ' B V,
    actualFlagshipBareFullNoiseA0Pair432 steps step hNM hL hOdd hκ0 hL' hOdd' hJ' hκ'
      cutC cutF lift r0 σ hcover B V χ,←mul_add]
  simp_rw [←Finset.sum_add_distrib,actualA0PhysicalFiberPairSplit432]
  exact actualFlagshipBareAllFiberStationarity432 steps step hNM hκ0 hκ' hJ' B V χ

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFlagshipBareFullPhysicalStationaryPair432
