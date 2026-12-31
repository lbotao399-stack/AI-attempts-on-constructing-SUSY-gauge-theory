import ActualOrdinaryPhysicalAliasInversion432
import ActualOrdinaryPhysicalX0OccurrenceRead432
import ActualOrdinaryPhysicalFineCellOrthogonality432

/-! Exact actual X0 residue mode of the complete physical pair
rectangle. Uses the same true ordered sample membership and
central residue, not an independently chosen fitted polynomial. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}

def actualRectangleResidueOffset432 (step:ActualOrdinaryHistoryStep)
    (r:HistAlias step.L):LiftVector:=fun i=>((r i).val:ℤ)-(((step.L-1)/2:ℕ):ℤ)

theorem actualRectangleResidueBound432 (step:ActualOrdinaryHistoryStep)
    (r:HistAlias step.L)(i:Fin 4):
    |actualRectangleResidueOffset432 step r i|≤(actualOrdinaryStationaryPatchRadius432 step:ℤ):=by
  have h:0<step.L:=step.hL
  have hr:=(r i).isLt
  unfold actualRectangleResidueOffset432 actualOrdinaryStationaryPatchRadius432
  have hL:step.L≤(step.J+3)*step.L-1:=by nlinarith
  have hb:|((r i).val:ℤ)-(((step.L-1)/2:ℕ):ℤ)|≤(step.L:ℤ):=by omega
  exact hb.trans (by exact_mod_cast hL)

def actualRectangleResidueMember432 (step:ActualOrdinaryHistoryStep)
    (r:HistAlias step.L):ActualOrdinaryStationaryRectangle432 step:=
  actualOrdinaryStationaryRectangleMember432 step (actualRectangleResidueOffset432 step r)
    (actualRectangleResidueBound432 step r)

theorem actualRectangleCentralResidueMember432 (step:ActualOrdinaryHistoryStep)
    (x:Paper.Lattice N):
    actualOrdinaryStationaryRectangleCentralMember432 step x=
      actualRectangleResidueMember432 step (actualA0FineResidue432 step x):=by
  apply actualOrdinaryStationaryRectangleLiftInjective432 step
  unfold actualRectangleResidueMember432 actualOrdinaryStationaryRectangleCentralMember432
  rw [actualOrdinaryStationaryRectangleMemberLift432,actualOrdinaryStationaryRectangleMemberLift432]
  rfl

def actualRectangleCenteredPairMode432 (step:ActualOrdinaryHistoryStep)
    (k:HistMomentum)(a:Fin 4→ℂ)(r:HistAlias step.L):ℂ:=
  actualPhysicalPairLaurent432 (actualOrdinaryStationaryRectangleLift432 step) k a
    (actualRectangleResidueMember432 step r)-
    (1/(step.L:ℂ)^(4*step.J))*
      ∑d:ActualFirstVariableOffsetChoice step.L step.J,
        actualPhysicalPairLaurent432 (actualOrdinaryStationaryRectangleLift432 step) k a
          (actualStationarySampleMember432 step d)

theorem actualRectanglePhysicalX0SingleAlias432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(cutC:Paper.Lattice M)(cutF:Paper.Lattice N)
    (σ:Paper.Lattice M→FrameOrder)(m:LiftVector)(l:HistAlias step.L)
    (a:Fin 4×Fin 3→ℂ)(χ:Fin 3→ℂ)(e:ActualJointGaugeSite432 N):
    let p:=fun i=>(actualPhysicalMeshMomentum432 M m i:ℂ)
    let data:=actualOrdinaryStationaryRectangleData432 step hNM cutC σ
    let read:=actualOrdinaryStationaryRectangleRead432 step hNM cutC cutF σ
    actualOrdinaryComplexPairX432 step data cutF read
      (fun j=>actualPhysicalCenteredMeshWave432 N (actualA0FineMeshIndex432 M step m l)
        (((step.L-1)/2:ℕ):ℤ) j.1.1*a (j.1.2,j.2))
      (fun j=>actualPhysicalCenteredMeshWave432 M m 0 j.1*χ j.2) e=
      actualPhysicalCenteredMeshWave432 M m 0 (actualOrdinaryJointParent432 step e.1)*
        (actualRectangleCenteredPairMode432 step (histAliasMomentum step.L p l)
          (fun i=>a (i,e.2)) (actualA0FineResidue432 step e.1)-χ e.2):=by
  dsimp only
  have hWave:=actualA0CoarseAliasWave432 step m l
  simp_rw [←hWave]
  rw [actualOrdinaryComplexPairXMesh432 step hNM cutC cutF
    (actualOrdinaryStationaryRectangleLift432 step) (actualOrdinaryStationaryRectangleRoot432 step)
    σ (actualOrdinaryStationaryRectangleSamples432 step)]
  simp_rw [hWave]
  unfold actualPhysicalCenteredPairLaurent432 actualRectangleCenteredPairMode432
  simp_rw [actualRectangleDataSampleMember432]
  unfold actualOrdinaryStationaryRectangleRead432
  rw [actualRectangleCentralResidueMember432]
  have hAlias:∀i,(actualPhysicalMeshMomentum432 N (actualA0FineMeshIndex432 M step m l) i:ℂ)=
      histAliasMomentum step.L (fun j=>(actualPhysicalMeshMomentum432 M m j:ℂ)) l i:=by
    intro i
    rw [actualA0FineMeshMomentumAlias432 step hNM]
    simp [physicalAliasMomentum,histAliasMomentum,Int.cast_sub]
  simp_rw [hAlias]

def actualPhysicalX0ResidueMode432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ):HistAlias step.L→ℂ:=
  fun r=>(∑l:HistAlias step.L,
    actualRectangleCenteredPairMode432 step (histAliasMomentum step.L p l) (a l) r)-χ

def actualPhysicalX0AliasMode432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ):HistAlias step.L→ℂ:=
  actualPhysicalResidueAnalysis432 step.L p (actualPhysicalX0ResidueMode432 step p a χ)

theorem actualPhysicalX0AliasModeExplicit432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ)(h:HistAlias step.L):
    actualPhysicalX0AliasMode432 step p a χ h=
      (∑l:HistAlias step.L,(1/(step.L:ℂ)^4)*
        ∑r:HistAlias step.L,(actualAliasPhysicalPhase432 step.L p h r)⁻¹*
          actualRectangleCenteredPairMode432 step (histAliasMomentum step.L p l) (a l) r)-
      ((1/(step.L:ℂ)^4)*∑r:HistAlias step.L,
        (actualAliasPhysicalPhase432 step.L p h r)⁻¹)*χ:=by
  unfold actualPhysicalX0AliasMode432 actualPhysicalResidueAnalysis432 actualPhysicalX0ResidueMode432
  simp_rw [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

theorem actualPhysicalX0AliasSynthesis432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ):
    actualPhysicalResidueSynthesis432 step.L p (actualPhysicalX0AliasMode432 step p a χ)=
      actualPhysicalX0ResidueMode432 step p a χ:=
  actualPhysicalResidueSynthesisAnalysis432 step.L step.hL p _

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualRectanglePhysicalX0SingleAlias432
#print axioms Step17Source.Occupied.Marked.actualPhysicalX0AliasSynthesis432
