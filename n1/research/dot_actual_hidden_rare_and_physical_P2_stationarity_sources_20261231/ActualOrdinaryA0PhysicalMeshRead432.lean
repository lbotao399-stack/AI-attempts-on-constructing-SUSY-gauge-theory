import ActualOrdinaryA0PhysicalCoverFourier432
import ActualOrdinaryPhysicalMeshPlaneWave432

/-! Actual A0 physical coarse plane wave through the complete
lifted Fourier kernel. Not an independently fitted column. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}

def actualFlagshipBareComplexA0432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (B:ActualStationaryLink M×Fin 3→ℂ):ActualStationaryLink N×Fin 3→ℂ:=
  fun e=>∑' z:LiftVector,∑ j:Fin 4,
    (actualFlagshipBareA0Kernel432 steps step e.1.1 z e.1.2 j:ℂ)*
      B ((actualOrdinaryStationaryCoarseShift step.L e.1.1 z,j),e.2)

def actualCompoundComplexA0432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (B:ActualStationaryLink M×Fin 3→ℂ):ActualStationaryLink N×Fin 3→ℂ:=
  fun e=>∑' z:LiftVector,∑ j:Fin 4,
    (actualOrdinaryStationaryA0Kernel steps step e.1.1 z e.1.2 j:ℂ)*
      B ((actualOrdinaryStationaryCoarseShift step.L e.1.1 z,j),e.2)

theorem actualA0CoarseShiftPeriodic432 (L:ℕ)(x:Paper.Lattice N)(z:LiftVector):
    actualOrdinaryStationaryCoarseShift (M:=M) L x z=
      actualOrdinaryPeriodicLift (actualOrdinaryScalarParent (M:=M) L x) z:=rfl

theorem actualFlagshipBareA0PhysicalMeshRead432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ)
    (m:LiftVector)(hM:actualPhysicalMeshMomentum432 M m∈physicalMomentumBox)
    (v:Fin 4×Fin 3→ℂ)(e:ActualStationaryLink N×Fin 3):
    actualFlagshipBareComplexA0432 steps step
      (fun b=>actualPhysicalCenteredMeshWave432 M m 0 b.1.1*v (b.1.2,b.2)) e=
    actualPhysicalCenteredMeshWave432 M m 0 (actualOrdinaryScalarParent (M:=M) step.L e.1.1)*
      ∑j:Fin 4,actualFlagshipBareA0Cell432 steps step (actualOrdinaryStationaryOffset step.L e.1.1)
        (actualPhysicalMeshMomentum432 M m) e.1.2 j*v (j,e.2):=by
  let p:ActualPhysicalClosedMomentum432:=⟨actualPhysicalMeshMomentum432 M m,hM⟩
  let wave:=actualPhysicalCenteredMeshWave432 M m 0 (actualOrdinaryScalarParent (M:=M) step.L e.1.1)
  let f:=fun (z:LiftVector)(j:Fin 4)=>(actualFlagshipBareA0Kernel432 steps step e.1.1 z e.1.2 j:ℂ)*
    Complex.exp (Complex.I*(dotLift p.val z:ℂ))
  have hs (j:Fin 4):HasSum (fun z=>f z j)
      (actualFlagshipBareA0Cell432 steps step (actualOrdinaryStationaryOffset step.L e.1.1)
        p.val e.1.2 j):=
    (actualFlagshipBareA0CoverFourier432 steps step hL hOdd hκ hL' hOdd' hJ hκ'
      e.1.1 e.1.2 j p).2
  have he (z:LiftVector):
      (∑j:Fin 4,(actualFlagshipBareA0Kernel432 steps step e.1.1 z e.1.2 j:ℂ)*
        (actualPhysicalCenteredMeshWave432 M m 0 (actualOrdinaryStationaryCoarseShift step.L e.1.1 z)*
          v (j,e.2)))=∑j:Fin 4,wave*(f z j*v (j,e.2)):=by
    apply Finset.sum_congr rfl
    intro j _
    rw [actualA0CoarseShiftPeriodic432,actualPhysicalCenteredMeshWaveShift432]
    unfold f wave p
    ring
  unfold actualFlagshipBareComplexA0432
  change (∑'z:LiftVector,∑j:Fin 4,(actualFlagshipBareA0Kernel432 steps step e.1.1 z e.1.2 j:ℂ)*
    (actualPhysicalCenteredMeshWave432 M m 0 (actualOrdinaryStationaryCoarseShift step.L e.1.1 z)*
      v (j,e.2)))=_
  simp_rw [he]
  rw [tsum_sum]
  · simp_rw [tsum_mul_left,tsum_mul_right,(hs _).tsum_eq]
    rw [←Finset.mul_sum]
    rfl
  · intro j _
    exact ((hs j).summable.mul_right (v (j,e.2))).mul_left wave

theorem actualCompoundA0PhysicalMeshRead432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ)
    (m:LiftVector)(hM:actualPhysicalMeshMomentum432 M m∈physicalMomentumBox)
    (v:Fin 4×Fin 3→ℂ)(e:ActualStationaryLink N×Fin 3):
    actualCompoundComplexA0432 steps step
      (fun b=>actualPhysicalCenteredMeshWave432 M m 0 b.1.1*v (b.1.2,b.2)) e=
    actualPhysicalCenteredMeshWave432 M m 0 (actualOrdinaryScalarParent (M:=M) step.L e.1.1)*
      ∑j:Fin 4,actualOrdinaryStationaryA0Cell steps step (actualOrdinaryStationaryOffset step.L e.1.1)
        (actualPhysicalMeshMomentum432 M m) e.1.2 j*v (j,e.2):=by
  let p:ActualPhysicalClosedMomentum432:=⟨actualPhysicalMeshMomentum432 M m,hM⟩
  let wave:=actualPhysicalCenteredMeshWave432 M m 0 (actualOrdinaryScalarParent (M:=M) step.L e.1.1)
  let f:=fun (z:LiftVector)(j:Fin 4)=>(actualOrdinaryStationaryA0Kernel steps step e.1.1 z e.1.2 j:ℂ)*
    Complex.exp (Complex.I*(dotLift p.val z:ℂ))
  have hs (j:Fin 4):HasSum (fun z=>f z j)
      (actualOrdinaryStationaryA0Cell steps step (actualOrdinaryStationaryOffset step.L e.1.1)
        p.val e.1.2 j):=
    (actualCompoundA0CoverFourier432 steps step hL hOdd hκ hL' hOdd' hJ hκ'
      e.1.1 e.1.2 j p).2
  have he (z:LiftVector):
      (∑j:Fin 4,(actualOrdinaryStationaryA0Kernel steps step e.1.1 z e.1.2 j:ℂ)*
        (actualPhysicalCenteredMeshWave432 M m 0 (actualOrdinaryStationaryCoarseShift step.L e.1.1 z)*
          v (j,e.2)))=∑j:Fin 4,wave*(f z j*v (j,e.2)):=by
    apply Finset.sum_congr rfl
    intro j _
    rw [actualA0CoarseShiftPeriodic432,actualPhysicalCenteredMeshWaveShift432]
    unfold f wave p
    ring
  unfold actualCompoundComplexA0432
  change (∑'z:LiftVector,∑j:Fin 4,(actualOrdinaryStationaryA0Kernel steps step e.1.1 z e.1.2 j:ℂ)*
    (actualPhysicalCenteredMeshWave432 M m 0 (actualOrdinaryStationaryCoarseShift step.L e.1.1 z)*
      v (j,e.2)))=_
  simp_rw [he]
  rw [tsum_sum]
  · simp_rw [tsum_mul_left,tsum_mul_right,(hs _).tsum_eq]
    rw [←Finset.mul_sum]
    rfl
  · intro j _
    exact ((hs j).summable.mul_right (v (j,e.2))).mul_left wave

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFlagshipBareA0PhysicalMeshRead432
#print axioms Step17Source.Occupied.Marked.actualCompoundA0PhysicalMeshRead432
