import ActualOrdinaryA0StationaryVectorPair432
import ActualOrdinaryA0FullPhysicalDecomposition432

/-! All-fiber actual stationarity, with true DFT amplitudes of
arbitrary physical coarse sources and arbitrary physical fine/
frame tests. No unpaired fiber or arbitrary amplitude substitute.
The remaining physical Gram/row identity connects this exact
amplitude read to the actual full uncut physical action. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}

def actualA0PhysicalFiberPair432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (B:ActualStationaryLink M×Fin 3→ℂ)
    (V:ActualStationaryLink N×Fin 3→ℂ)(χ:Paper.Lattice M×Fin 3→ℂ)
    (a:HistAlias M.val)(c:Fin 3):ℂ:=
  let p:HistMomentum:=fun i=>(actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M a) i:ℂ)
  let b:=fun i=>actualA0CoarseFourierAmplitude432 M B a i c
  let v:=fun l i=>actualA0FineFourierAmplitude432 step hNM V a l i c
  let t:=actualA0CoarseScalarFourierAmplitude432 M (fun y=>χ (y,c)) a
  (∑l:HistAlias step.L,∑i:Fin 4,
    star (v l i)*((step.L:ℂ)^4*(∑r:Fin 4,
      actualHistCurvatureK432 S (histAliasMomentum step.L p l) i r*
        actualA0AliasVector432 S step p b l r)+
    (step.κ:ℂ)*histFilterStar step.L step.J (histAliasMomentum step.L p l) i*
      actualA0CoarseResidual432 S step p b i))-
    star t*((step.κ:ℂ)*∑i:Fin 4,histQstar p i*
      actualA0CoarseResidual432 S step p b i)

theorem actualFlagshipBarePhysicalFiberPairZero432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(hκ:∀s∈steps,0<s.κ)(hκ':0<step.κ)(hJ:0<step.J)
    (B:ActualStationaryLink M×Fin 3→ℂ)(V:ActualStationaryLink N×Fin 3→ℂ)
    (χ:Paper.Lattice M×Fin 3→ℂ)(a:HistAlias M.val)(c:Fin 3):
    actualA0PhysicalFiberPair432 (actualOrdinaryBareDiagonalHistory432 steps) step hNM B V χ a c=0:=by
  let p:HistMomentum:=fun i=>(actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M a) i:ℂ)
  have hp:ActualHistoryRealCube432 p:=actualA0PhysicalBoxReal432 _
    (actualPhysicalCenteredMeshInBox432 M a)
  have h:=actualA0FlagshipBarePhysicalStationarity432 steps step hκ hκ' hJ p hp
  exact actualA0StationaryFiberPair432 _ step p hκ'.ne' h _ _ _

theorem actualCompoundPhysicalFiberPairZero432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(hκ:∀s∈steps,0<s.κ)(hκ':0<step.κ)(hJ:0<step.J)
    (B:ActualStationaryLink M×Fin 3→ℂ)(V:ActualStationaryLink N×Fin 3→ℂ)
    (χ:Paper.Lattice M×Fin 3→ℂ)(a:HistAlias M.val)(c:Fin 3):
    actualA0PhysicalFiberPair432 (actualDiagonalHistory steps) step hNM B V χ a c=0:=by
  let p:HistMomentum:=fun i=>(actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M a) i:ℂ)
  have hp:ActualHistoryRealCube432 p:=actualA0PhysicalBoxReal432 _
    (actualPhysicalCenteredMeshInBox432 M a)
  have h:=actualA0HardTwoPhysicalStationarity432 steps step hκ hκ' hJ p hp
  exact actualA0StationaryFiberPair432 _ step p hκ'.ne' h _ _ _

/-- All actual coarse fibers and physical color coordinates. The
common physical coarse volume M⁴ is restored once. -/
theorem actualFlagshipBareAllFiberStationarity432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(hκ:∀s∈steps,0<s.κ)(hκ':0<step.κ)(hJ:0<step.J)
    (B:ActualStationaryLink M×Fin 3→ℂ)(V:ActualStationaryLink N×Fin 3→ℂ)
    (χ:Paper.Lattice M×Fin 3→ℂ):
    (M.val:ℂ)^4*(∑a:HistAlias M.val,∑c:Fin 3,
      actualA0PhysicalFiberPair432 (actualOrdinaryBareDiagonalHistory432 steps)
        step hNM B V χ a c)=0:=by
  simp [actualFlagshipBarePhysicalFiberPairZero432 steps step hNM hκ hκ' hJ B V χ]

theorem actualCompoundAllFiberStationarity432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(hκ:∀s∈steps,0<s.κ)(hκ':0<step.κ)(hJ:0<step.J)
    (B:ActualStationaryLink M×Fin 3→ℂ)(V:ActualStationaryLink N×Fin 3→ℂ)
    (χ:Paper.Lattice M×Fin 3→ℂ):
    (M.val:ℂ)^4*(∑a:HistAlias M.val,∑c:Fin 3,
      actualA0PhysicalFiberPair432 (actualDiagonalHistory steps)
        step hNM B V χ a c)=0:=by
  simp [actualCompoundPhysicalFiberPairZero432 steps step hNM hκ hκ' hJ B V χ]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFlagshipBareAllFiberStationarity432
#print axioms Step17Source.Occupied.Marked.actualCompoundAllFiberStationarity432
