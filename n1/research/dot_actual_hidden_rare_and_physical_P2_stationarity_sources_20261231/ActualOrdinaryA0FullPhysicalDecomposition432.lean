import ActualOrdinaryA0PhysicalFiniteLinearity432
import ActualOrdinaryPhysicalCrossFiberInner432

/-! Actual full finite coarse DFT of an arbitrary physical
potential and exact complete actual A0 superposition. Literal
bare and compound histories treated separately. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}

def actualA0CoarseModePhase432 (M:ℕ+)(a:HistAlias M.val):ℂ:=
  Complex.exp (Complex.I*(∑i:Fin 4,(actualPhysicalMeshMomentum432 M
    (actualPhysicalCenteredMeshIndex432 M a) i:ℂ)*
      ((-(((M.val-1)/2:ℕ):ℤ):ℤ):ℂ)))

def actualA0CoarseScalarFourierAmplitude432 (M:ℕ+)(F:Paper.Lattice M→ℂ)
    (a:HistAlias M.val):ℂ:=
  actualA0CoarseModePhase432 M a*(1/(M.val:ℂ)^4)*
    ∑y:Paper.Lattice M,(actualPhysicalDFTWave432 M a y)⁻¹*F y

theorem actualA0CoarseScalarDecomposition432 (F:Paper.Lattice M→ℂ)(y:Paper.Lattice M):
    F y=∑a:HistAlias M.val,
      actualPhysicalCenteredMeshWave432 M (actualPhysicalCenteredMeshIndex432 M a) 0 y*
        actualA0CoarseScalarFourierAmplitude432 M F a:=by
  have h:=actualPhysicalDFTExactInversion432 M F y
  rw [←h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have he:actualPhysicalDFTWave432 M a y=actualA0CoarseModePhase432 M a*
    actualPhysicalCenteredMeshWave432 M (actualPhysicalCenteredMeshIndex432 M a) 0 y:=by
    unfold actualPhysicalDFTWave432 actualA0CoarseModePhase432
    exact actualPhysicalMeshWaveCenterShift432 M (actualPhysicalCenteredMeshIndex432 M a)
      (((M.val-1)/2:ℕ):ℤ) 0 y
  rw [he]
  unfold actualA0CoarseScalarFourierAmplitude432
  ring

theorem actualA0CoarseFrameDecomposition432 (χ:Paper.Lattice M×Fin 3→ℂ)
    (e:Paper.Lattice M×Fin 3):
    χ e=∑a:HistAlias M.val,
      actualPhysicalCenteredMeshWave432 M (actualPhysicalCenteredMeshIndex432 M a) 0 e.1*
        actualA0CoarseScalarFourierAmplitude432 M (fun y=>χ (y,e.2)) a:=
  actualA0CoarseScalarDecomposition432 (fun y=>χ (y,e.2)) e.1

def actualA0CoarseFourierAmplitude432 (M:ℕ+)(B:ActualStationaryLink M×Fin 3→ℂ)
    (a:HistAlias M.val)(i:Fin 4)(c:Fin 3):ℂ:=
  actualA0CoarseModePhase432 M a*(1/(M.val:ℂ)^4)*
    ∑y:Paper.Lattice M,(actualPhysicalDFTWave432 M a y)⁻¹*B ((y,i),c)

theorem actualA0FullCoarseDecomposition432 (B:ActualStationaryLink M×Fin 3→ℂ)
    (e:ActualStationaryLink M×Fin 3):
    B e=∑a:HistAlias M.val,
      actualPhysicalCenteredMeshWave432 M (actualPhysicalCenteredMeshIndex432 M a) 0 e.1.1*
        actualA0CoarseFourierAmplitude432 M B a e.1.2 e.2:=by
  have h:=actualPhysicalDFTExactInversion432 M (fun y=>B ((y,e.1.2),e.2)) e.1.1
  change _=B e at h
  rw [←h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have he:actualPhysicalDFTWave432 M a e.1.1=actualA0CoarseModePhase432 M a*
    actualPhysicalCenteredMeshWave432 M (actualPhysicalCenteredMeshIndex432 M a) 0 e.1.1:=by
    unfold actualPhysicalDFTWave432 actualA0CoarseModePhase432
    exact actualPhysicalMeshWaveCenterShift432 M (actualPhysicalCenteredMeshIndex432 M a)
      (((M.val-1)/2:ℕ):ℤ) 0 e.1.1
  rw [he]
  unfold actualA0CoarseFourierAmplitude432
  ring

theorem actualFlagshipBareA0FullFineDecomposition432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ)
    (B:ActualStationaryLink M×Fin 3→ℂ)(e:ActualStationaryLink N×Fin 3):
    actualFlagshipBareComplexA0432 steps step B e=
      ∑a:HistAlias M.val,∑l:HistAlias step.L,
        actualPhysicalCenteredMeshWave432 N
          (actualA0FineMeshIndex432 M step (actualPhysicalCenteredMeshIndex432 M a) l)
          (((step.L-1)/2:ℕ):ℤ) e.1.1*
        actualA0FineAliasAmplitude432 (actualOrdinaryBareDiagonalHistory432 steps) step
          (actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M a))
          (fun j=>actualA0CoarseFourierAmplitude432 M B a j.1 j.2) l e.1.2 e.2:=by
  let C:=fun (a:HistAlias M.val)(p:ActualStationaryLink M×Fin 3)=>
    actualPhysicalCenteredMeshWave432 M (actualPhysicalCenteredMeshIndex432 M a) 0 p.1.1*
      actualA0CoarseFourierAmplitude432 M B a p.1.2 p.2
  have hB:B=(fun e=>∑a:HistAlias M.val,(1:ℂ)*C a e):=by
    funext e; simpa [C] using actualA0FullCoarseDecomposition432 B e
  have hAbs:=actualFlagshipBareA0CoverAbsFromHistory432 (N:=N) steps step hL hOdd hκ hL' hOdd' hJ hκ'
  conv_lhs => rw [hB]
  rw [actualFlagshipBareA0ComplexFiniteCombination432 steps step hAbs]
  simp only [one_mul]
  apply Finset.sum_congr rfl
  intro a _
  exact actualFlagshipBareA0FineAliasExpansion432 steps step hNM hL hOdd hκ hL' hOdd' hJ hκ'
    (actualPhysicalCenteredMeshIndex432 M a) (actualPhysicalCenteredMeshInBox432 M a)
    (fun j=>actualA0CoarseFourierAmplitude432 M B a j.1 j.2) e

theorem actualCompoundA0FullFineDecomposition432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ)
    (B:ActualStationaryLink M×Fin 3→ℂ)(e:ActualStationaryLink N×Fin 3):
    actualCompoundComplexA0432 steps step B e=
      ∑a:HistAlias M.val,∑l:HistAlias step.L,
        actualPhysicalCenteredMeshWave432 N
          (actualA0FineMeshIndex432 M step (actualPhysicalCenteredMeshIndex432 M a) l)
          (((step.L-1)/2:ℕ):ℤ) e.1.1*
        actualA0FineAliasAmplitude432 (actualDiagonalHistory steps) step
          (actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M a))
          (fun j=>actualA0CoarseFourierAmplitude432 M B a j.1 j.2) l e.1.2 e.2:=by
  let C:=fun (a:HistAlias M.val)(p:ActualStationaryLink M×Fin 3)=>
    actualPhysicalCenteredMeshWave432 M (actualPhysicalCenteredMeshIndex432 M a) 0 p.1.1*
      actualA0CoarseFourierAmplitude432 M B a p.1.2 p.2
  have hB:B=(fun e=>∑a:HistAlias M.val,(1:ℂ)*C a e):=by
    funext e; simpa [C] using actualA0FullCoarseDecomposition432 B e
  have hAbs:=actualCompoundA0CoverAbsFromHistory432 (N:=N) steps step hL hOdd hκ hL' hOdd' hJ hκ'
  conv_lhs => rw [hB]
  rw [actualCompoundA0ComplexFiniteCombination432 steps step hAbs]
  simp only [one_mul]
  apply Finset.sum_congr rfl
  intro a _
  exact actualCompoundA0FineAliasExpansion432 steps step hNM hL hOdd hκ hL' hOdd' hJ hκ'
    (actualPhysicalCenteredMeshIndex432 M a) (actualPhysicalCenteredMeshInBox432 M a)
    (fun j=>actualA0CoarseFourierAmplitude432 M B a j.1 j.2) e

/-- Coarse-fiber/fine-alias coordinates of every arbitrary true
finite physical fine test potential. Global DFT center is
converted only by the exact nonzero constant mode phase. -/
def actualA0FineFourierAmplitude432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(V:ActualStationaryLink N×Fin 3→ℂ)
    (a:HistAlias M.val)(l:HistAlias step.L)(i:Fin 4)(c:Fin 3):ℂ:=
  actualA0GlobalFinePhase432 (N:=N) step a l*(1/(N.val:ℂ)^4)*
    ∑x:Paper.Lattice N,
      (actualPhysicalDFTWave432 N (actualA0FineGlobalIndex432 step hNM a l) x)⁻¹*
      V ((x,i),c)

theorem actualA0FullFineTestDecomposition432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)(hOdd:step.L%2=1)
    (V:ActualStationaryLink N×Fin 3→ℂ)(e:ActualStationaryLink N×Fin 3):
    V e=∑a:HistAlias M.val,∑l:HistAlias step.L,
      actualA0AllFineWave432 step a l e.1.1*
        actualA0FineFourierAmplitude432 step hNM V a l e.1.2 e.2:=by
  let E:=actualA0FineGlobalIndexEquiv432 (N:=N) (M:=M) step hNM
  let f:=fun a:HistAlias N.val=>
      actualPhysicalDFTWave432 N a e.1.1*
        ∑x:Paper.Lattice N,(actualPhysicalDFTWave432 N a x)⁻¹*V ((x,e.1.2),e.2)
  have h:=actualPhysicalDFTExactInversion432 N (fun x=>V ((x,e.1.2),e.2)) e.1.1
  change (1/(N.val:ℂ)^4)*(∑a,f a)=V e at h
  rw [←h,←E.sum_comp,Finset.mul_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro l _
  change _=_
  unfold f actualA0FineFourierAmplitude432
  change (1/(N.val:ℂ)^4)*(actualPhysicalDFTWave432 N
    (actualA0FineGlobalIndex432 step hNM a l) e.1.1*_) = _
  rw [actualA0GlobalFineWaveFactor432 step hNM hOdd]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFlagshipBareA0FullFineDecomposition432
#print axioms Step17Source.Occupied.Marked.actualCompoundA0FullFineDecomposition432
#print axioms Step17Source.Occupied.Marked.actualA0FullFineTestDecomposition432
