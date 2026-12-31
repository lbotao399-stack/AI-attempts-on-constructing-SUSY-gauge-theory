import ActualPhysicalRowMatrixRegistration432
import OriginalActualRepairMarkHaloLocality851

/-! Complete structural (not numerical nonzero) read set of the
actual registered old same-level and mixed M_f entries. Every
lift label permitted by true endpoint and length guards contributes
its full stored positive/negative predecessor read set. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualRepairPathCompatibility851
noncomputable section
open scoped BigOperators Matrix
variable {n m:ℕ}[NeZero n][NeZero m]

def actualOldSameLevelEntryReads432(R:ℕ)(x y:Site n):Finset (Link n):=by
  classical
  exact Finset.univ.biUnion (fun u:Fin 4→Fin (2*R+1)=>
    let p:=canonicalRoute (boundedLiftVector R u)
    if p.length≤R ∧ endSigned x p=y then (actualRouteReads x p).toFinset else ∅)

theorem actualOldSameLevelEntryReadEq432{A B:Type}(F:FlatSymbol A B)
    (U V:Config n)(R:ℕ)(x y:Site n)(a:A)(b:B)(ca cb:Fin 3)
    (h:∀e∈actualOldSameLevelEntryReads432 R x y,U e=V e):
    actualCanonicalGaugeCoefficient F U R x y a b ca cb=
      actualCanonicalGaugeCoefficient F V R x y a b ca cb:=by
  classical
  unfold actualCanonicalGaugeCoefficient
  apply Finset.sum_congr rfl
  intro u _
  dsimp
  split
  · rename_i hcut
    congr 1
    apply gaugeTransportEntryActualReads
    intro e he
    apply h e
    unfold actualOldSameLevelEntryReads432
    apply Finset.mem_biUnion.mpr
    refine ⟨u,Finset.mem_univ _,?_⟩
    simpa [hcut] using he
  · rfl

def actualOldMixedEntryReads432(step:ActualOrdinaryHistoryStep)(R:ℕ)(x:Site n)(y:Site m):Finset (Link n):=by
  classical
  exact Finset.univ.biUnion (fun u:Fin 4→Fin (2*R+1)=>
    let z:=boundedLiftVector R u
    let r:=actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)
    let p:=canonicalRoute (registeredMixedDisplacement step.L r z)
    if registeredCellHit (nativeCenteredParent step.L x) z y ∧ p.length≤R then (actualRouteReads x p).toFinset else ∅)

theorem actualOldMixedEntryReadEq432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(U V:Config n)(R:ℕ)(x:Site n)(y:Site m)
    (a b:HistDoubledTwo)(ca cb:Fin 3)
    (h:∀e∈actualOldMixedEntryReads432 step R x y,U e=V e):
    registeredOrdinaryMf S step c U R x y a b ca cb=
      registeredOrdinaryMf S step c V R x y a b ca cb:=by
  classical
  unfold registeredOrdinaryMf
  apply Finset.sum_congr rfl
  intro u _
  dsimp
  split
  · rename_i hhit
    unfold actualOrdinaryMfPhysicalPath actualPrescribedGaugePathCoefficient
    split
    · rename_i hcut
      congr 1
      apply gaugeTransportEntryActualReads
      intro e he
      apply h e
      unfold actualOldMixedEntryReads432
      apply Finset.mem_biUnion.mpr
      refine ⟨u,Finset.mem_univ _,?_⟩
      simpa [hhit,hcut] using he
    · rfl
  · rfl
end
end Step17Source.Occupied.Marked
