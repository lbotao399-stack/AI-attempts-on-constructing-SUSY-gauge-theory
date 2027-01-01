import ActualOrdinaryPhysicalX0FullAlias432
import ActualOrdinaryPhysicalSiteTNonzero432

/-! Literal full ordinary L0 physical alias coefficient. The
real source T is not an independent Fourier multiplier; the
actual matrix identity and current physical mesh determine it.
The X alias coefficient contains one coarse replication term. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}

def actualOrdinaryFineSiteAliasSynthesis432 (step:ActualOrdinaryHistoryStep)
    (m:LiftVector)(a:HistAlias step.L→Fin 3→ℂ):ActualJointGaugeSite432 N→ℂ:=
  fun e=>∑l:HistAlias step.L,
    actualPhysicalCenteredMeshWave432 N (actualA0FineMeshIndex432 M step m l)
      (((step.L-1)/2:ℕ):ℤ) e.1*a l e.2

theorem actualOrdinaryFineAliasMomentumComplex432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(m:LiftVector)(l:HistAlias step.L):
    (fun i=>(actualPhysicalMeshMomentum432 N (actualA0FineMeshIndex432 M step m l) i:ℂ))=
      histAliasMomentum step.L (fun i=>(actualPhysicalMeshMomentum432 M m i:ℂ)) l:=by
  funext i
  rw [actualA0FineMeshMomentumAlias432 step hNM]
  simp [physicalAliasMomentum,histAliasMomentum,Int.cast_sub]

theorem actualRectanglePhysicalX0FullAliasSynthesis432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(cutC:Paper.Lattice M)(cutF:Paper.Lattice N)
    (σ:Paper.Lattice M→FrameOrder)(m:LiftVector)
    (a:HistAlias step.L→Fin 4×Fin 3→ℂ)(χ:Fin 3→ℂ):
    let p:=fun i=>(actualPhysicalMeshMomentum432 M m i:ℂ)
    let data:=actualOrdinaryStationaryRectangleData432 step hNM cutC σ
    let read:=actualOrdinaryStationaryRectangleRead432 step hNM cutC cutF σ
    actualPhysicalComplexMatrixAction432 (actualOrdinaryJointXMatrix432 step data cutF read)
      ((∑l:HistAlias step.L,actualX0FineAliasTangent432 (N:=N) (M:=M) step m l (a l))+
        actualX0CoarseTangent432 (N:=N) (M:=M) m χ)=
      actualOrdinaryFineSiteAliasSynthesis432 (N:=N) (M:=M) step m
        (fun h c=>actualPhysicalX0AliasMode432 step p (fun l i=>a l (i,c)) (χ c) h):=by
  dsimp only
  funext e
  rw [actualRectanglePhysicalX0FullAlias432 step hNM cutC cutF σ]
  unfold actualOrdinaryFineSiteAliasSynthesis432
  simp_rw [actualA0FineAliasWave432 step hNM,actualA0PhysicalCellPhaseEq432]
  simp_rw [mul_assoc,←Finset.mul_sum]
  change _=actualPhysicalCenteredMeshWave432 M m 0 (actualOrdinaryJointParent432 step e.1)*
    actualPhysicalResidueSynthesis432 step.L (fun i=>(actualPhysicalMeshMomentum432 M m i:ℂ))
      (actualPhysicalX0AliasMode432 step _ (fun l i=>a l (i,e.2)) (χ e.2))
      (actualA0FineResidue432 step e.1)
  rw [actualPhysicalX0AliasSynthesis432]

def actualOrdinarySiteAliasTau432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L):ℂ:=(1/(step.L:ℂ))^2/
      actualOrdinaryGaugeSiteSymbol432 step (histAliasMomentum step.L p l)

theorem actualOrdinarySitePowerAliasSynthesis432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(m:LiftVector)(n:ℕ)(a:HistAlias step.L→Fin 3→ℂ):
    let p:=fun i=>(actualPhysicalMeshMomentum432 M m i:ℂ)
    actualPhysicalComplexMatrixAction432 ((actualOrdinaryJointSiteT432 (N:=N) step)^n)
      (actualOrdinaryFineSiteAliasSynthesis432 (N:=N) (M:=M) step m a)=
      actualOrdinaryFineSiteAliasSynthesis432 (N:=N) (M:=M) step m
        (fun l c=>actualOrdinarySiteAliasTau432 step p l^n*a l c):=by
  dsimp only
  unfold actualOrdinaryFineSiteAliasSynthesis432
  rw [show (fun e:ActualJointGaugeSite432 N=>∑l:HistAlias step.L,
    actualPhysicalCenteredMeshWave432 N (actualA0FineMeshIndex432 M step m l)
      (((step.L-1)/2:ℕ):ℤ) e.1*a l e.2)=
    ∑l:HistAlias step.L,fun e:ActualJointGaugeSite432 N=>
      actualPhysicalCenteredMeshWave432 N (actualA0FineMeshIndex432 M step m l)
        (((step.L-1)/2:ℕ):ℤ) e.1*a l e.2 by funext e; simp]
  rw [actualPhysicalComplexMatrixActionVectorSum432]
  funext e
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [actualOrdinaryPhysicalSiteTPowerMeshActual432,
    actualOrdinaryFineAliasMomentumComplex432 step hNM]
  unfold actualOrdinarySiteAliasTau432
  ring

def actualOrdinaryFineTransposeAliasMode432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4×Fin 3→ℂ)(l:HistAlias step.L)(c:Fin 3):ℂ:=
  ∑i:Fin 4,-histQ (-(histAliasMomentum step.L p l)) i*a l (i,c)

theorem actualOrdinaryFineTransposeAliasSynthesis432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(m:LiftVector)(a:HistAlias step.L→Fin 4×Fin 3→ℂ):
    let p:=fun i=>(actualPhysicalMeshMomentum432 M m i:ℂ)
    actualPhysicalComplexMatrixAction432 (actualOrdinaryJointRFineMatrix432 N)ᵀ
      (∑l:HistAlias step.L,fun e:ActualJointFineLink432 N=>
        actualPhysicalCenteredMeshWave432 N (actualA0FineMeshIndex432 M step m l)
          (((step.L-1)/2:ℕ):ℤ) e.1.1*a l (e.1.2,e.2))=
      actualOrdinaryFineSiteAliasSynthesis432 (N:=N) (M:=M) step m
        (actualOrdinaryFineTransposeAliasMode432 step p a):=by
  dsimp only
  rw [actualPhysicalComplexMatrixActionVectorSum432]
  funext e
  unfold actualOrdinaryFineSiteAliasSynthesis432
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [actualOrdinaryRfineTransposeComplexMatrixRead432,
    actualOrdinaryComplexRfineTransposeMesh432,
    actualOrdinaryFineAliasMomentumComplex432 step hNM]
  rfl

def actualOrdinaryCompletionL0AliasMode432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4×Fin 3→ℂ)(χ:Fin 3→ℂ)
    (l:HistAlias step.L)(c:Fin 3):ℂ:=
  (∑i:Fin 4,actualOrdinarySiteAliasTau432 step p l^i.val)*
      actualOrdinaryFineTransposeAliasMode432 step p a l c+
    (1/(step.L:ℂ))^2*actualOrdinarySiteAliasTau432 step p l^3*
      actualPhysicalX0AliasMode432 step p (fun h i=>a h (i,c)) (χ c) l

theorem actualRectanglePhysicalL0FullAlias432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(cutC:Paper.Lattice M)(cutF:Paper.Lattice N)
    (σ:Paper.Lattice M→FrameOrder)(m:LiftVector)
    (a:HistAlias step.L→Fin 4×Fin 3→ℂ)(χ:Fin 3→ℂ):
    let p:=fun i=>(actualPhysicalMeshMomentum432 M m i:ℂ)
    let data:=actualOrdinaryStationaryRectangleData432 step hNM cutC σ
    let read:=actualOrdinaryStationaryRectangleRead432 step hNM cutC cutF σ
    actualPhysicalComplexMatrixAction432 (actualOrdinaryJointCompletionL432 step data cutF read)
      ((∑l:HistAlias step.L,actualX0FineAliasTangent432 (N:=N) (M:=M) step m l (a l))+
        actualX0CoarseTangent432 (N:=N) (M:=M) m χ)=
      actualOrdinaryFineSiteAliasSynthesis432 (N:=N) (M:=M) step m
        (actualOrdinaryCompletionL0AliasMode432 step p a χ):=by
  dsimp only
  let data:=actualOrdinaryStationaryRectangleData432 step hNM cutC σ
  let read:=actualOrdinaryStationaryRectangleRead432 step hNM cutC cutF σ
  let v:ActualJointTangent432 N M→ℂ:=(∑l:HistAlias step.L,
    actualX0FineAliasTangent432 (N:=N) (M:=M) step m l (a l))+
      actualX0CoarseTangent432 (N:=N) (M:=M) m χ
  let T:=actualOrdinaryJointSiteT432 (N:=N) step
  have hA:(fun j:ActualJointFineLink432 N=>v (.inl j))=
      ∑l:HistAlias step.L,fun j:ActualJointFineLink432 N=>
        actualPhysicalCenteredMeshWave432 N (actualA0FineMeshIndex432 M step m l)
          (((step.L-1)/2:ℕ):ℤ) j.1.1*a l (j.1.2,j.2):=by
    funext j; simp [v,actualX0FineAliasTangent432,actualX0CoarseTangent432]
  have hR:=actualOrdinaryFineTransposeAliasSynthesis432 (N:=N) step hNM m a
  rw [actualOrdinaryRfineTransposeComplexMatrixRead432,←hA] at hR
  have hX:=actualRectanglePhysicalX0FullAliasSynthesis432 step hNM cutC cutF σ m a χ
  rw [actualOrdinaryJointXComplexMatrixRead432 step hNM cutC cutF
    (actualOrdinaryStationaryRectangleLift432 step) (actualOrdinaryStationaryRectangleRoot432 step)
    σ (actualOrdinaryStationaryRectangleSamples432 step)
    (actualOrdinaryStationaryRectangleRootLift432 step) read] at hX
  change actualPhysicalComplexMatrixAction432 (actualOrdinaryJointCompletionL432 step data cutF read) v=_
  rw [actualOrdinaryPhysicalCompletionL0Read432 step hNM cutC cutF
    (actualOrdinaryStationaryRectangleLift432 step) (actualOrdinaryStationaryRectangleRoot432 step)
    σ (actualOrdinaryStationaryRectangleSamples432 step)
    (actualOrdinaryStationaryRectangleRootLift432 step) read,hR,hX]
  simp_rw [actualOrdinarySitePowerAliasSynthesis432 step hNM]
  funext e
  unfold actualOrdinaryFineSiteAliasSynthesis432 actualOrdinaryCompletionL0AliasMode432
  simp only [Pi.add_apply,Finset.sum_apply,Finset.mul_sum,add_mul,mul_add]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_add_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro l _ <;> ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualRectanglePhysicalL0FullAlias432
