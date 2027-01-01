import ActualOrdinaryX0ResidueSchurPerturb432

/-! Exact phase equality for each true stored occurrence in the
counting-only residue bank. The reciprocal alias wave is the
actual finite character; its lifted displacement retains all
winding. Multiplying by the distributed coarse phase recovers
the actual full lifted path momentum k_l. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators

def actualX0ResidueAliasIndex432 (step:ActualOrdinaryHistoryStep)(l:HistAlias step.L):LiftVector:=
  fun i=>((l i).val:ℤ)-(((step.L-1)/2:ℕ):ℤ)

def actualX0ResidueDistributedPhase432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (x:Paper.Lattice (actualOrdinaryResiduePeriod432 step)):ℂ:=
  Complex.exp (Complex.I*∑i:Fin 4,p i*(actualOrdinaryStationaryOffset step.L x i:ℂ)/(step.L:ℂ))

theorem actualX0ResidueCoarseSingletonWave432 (m:LiftVector)(y:Paper.Lattice (1:ℕ+)):
    actualPhysicalCenteredMeshWave432 (1:ℕ+) m 0 y=1:=by
  unfold actualPhysicalCenteredMeshWave432
  have hval:∀i:Fin 4,(y i).val=0:=by intro i; have h:=ZMod.val_lt (y i); simpa using (Nat.lt_one_iff.mp h)
  simp [hval]

theorem actualX0ResidueStoredWave432 (step:ActualOrdinaryHistoryStep)(l:HistAlias step.L)
    (y:Paper.Lattice (1:ℕ+))(z:LiftVector):
    actualPhysicalCenteredMeshWave432 (actualOrdinaryResiduePeriod432 step)
      (actualX0ResidueAliasIndex432 step l) (((step.L-1)/2:ℕ):ℤ)
      (actualOrdinaryPeriodicLift (actualSmoothRoot step.L y) z)=
      Complex.exp (Complex.I*(dotLift (actualPhysicalMeshMomentum432
        (actualOrdinaryResiduePeriod432 step) (actualX0ResidueAliasIndex432 step l)) z:ℂ)):=by
  rw [actualPhysicalCenteredMeshWaveShift432]
  have hNM:(actualOrdinaryResiduePeriod432 step).val=step.L*(1:ℕ+).val:=by simp [actualOrdinaryResiduePeriod432]
  rw [actualPhysicalMeshRootPhase432 step.L step.hL hNM,
    actualX0ResidueCoarseSingletonWave432,one_mul]

theorem actualX0ResidueLiftedAliasPhase432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L)(x:Paper.Lattice (actualOrdinaryResiduePeriod432 step))
    (z:ActualOrdinaryStationaryRectangle432 step):
    actualX0ResidueDistributedPhase432 step p x*
      (actualOrdinaryX0TruePhase432 step p x z*
        actualPhysicalCenteredMeshWave432 (actualOrdinaryResiduePeriod432 step)
          (actualX0ResidueAliasIndex432 step l) (((step.L-1)/2:ℕ):ℤ)
          (actualOrdinaryPeriodicLift
            (actualSmoothRoot step.L (actualOrdinaryJointParent432 (M:=1) step x))
            (actualOrdinaryStationaryRectangleLift432 step z)))=
      actualRectPhase432 (ActualStationarySide432 step) (actualOrdinaryStationaryPatchRadius432 step)
        (histAliasMomentum step.L p l) z:=by
  rw [actualX0ResidueStoredWave432]
  unfold actualX0ResidueDistributedPhase432 actualOrdinaryX0TruePhase432 actualRectPhase432
  rw [←Complex.exp_add,←Complex.exp_add]
  congr 1
  unfold dotLift
  push_cast
  simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold actualPhysicalMeshMomentum432 actualX0ResidueAliasIndex432 actualOrdinaryResiduePeriod432
    histAliasMomentum actualRectRelativeLift432 actualOrdinaryStationaryRectangleLift432
  push_cast
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualX0ResidueLiftedAliasPhase432
