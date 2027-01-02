import ActualOldRegisteredOrdinaryInputCoreUnified432
import ActualOldNativeRawFullReadRoster432
/-! Exact value locality of original native transported ell/Mf/Mn/ellc
kernel; all literal lifted path labels with physical length cutoff,
including zero Fourier values. No numerical-nonzero read deletion. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeGroupedPathPrice851
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {n m:ℕ}[NeZero n][NeZero m]
def actualOldNativeCutCanonicalPathReads432(R:ℕ)(x:Site n):Finset (Link n):=by
  classical
  exact (Finset.univ:Finset (Fin 4→Fin (2*R+1))).biUnion (fun u=>
    let p:=canonicalRoute (boundedLiftVector R u)
    if p.length≤R then (actualRouteReads x p).toFinset else ∅)
def actualOldNativeCutMixedPathReads432(step:ActualOrdinaryHistoryStep)(R:ℕ)(x:Site n):Finset (Link n):=by
  classical
  exact (Finset.univ:Finset (Fin 4→Fin (2*R+1))).biUnion (fun u=>
    let r:=actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)
    let p:=canonicalRoute (registeredMixedDisplacement step.L r (boundedLiftVector R u))
    if p.length≤R then (actualRouteReads x p).toFinset else ∅)

theorem actualOldNativeCanonicalGaugeValueLocal432 {A B:Type}(F:FlatSymbol A B)(U V:Config n)(R:ℕ)(x y:Site n)(a:A)(b:B)(ca cb:Fin 3)
    (h:∀l∈actualOldNativeCutCanonicalPathReads432 R x,U l=V l):
    actualCanonicalGaugeCoefficient F U R x y a b ca cb=actualCanonicalGaugeCoefficient F V R x y a b ca cb:=by
  classical
  unfold actualCanonicalGaugeCoefficient
  apply Finset.sum_congr rfl
  intro u _
  dsimp only
  split
  · rename_i hu
    have he:=gaugeTransportEntryActualReads U V x (canonicalRoute (boundedLiftVector R u)) ca cb (fun l hl=>h l (Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,by
      dsimp only
      rw [if_pos hu.1]
      exact List.mem_toFinset.mpr hl⟩))
    rw [he]
  · rfl

theorem actualOldNativeRegisteredMfValueLocal432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(c:ActualOrdinaryRowConstants)
    (U V:Config n)(R:ℕ)(x:Site n)(y:Site m)(a b:HistDoubledTwo)(ca cb:Fin 3)
    (h:∀l∈actualOldNativeCutMixedPathReads432 step R x,U l=V l):
    registeredOrdinaryMf S step c U R x y a b ca cb=registeredOrdinaryMf S step c V R x y a b ca cb:=by
  classical
  unfold registeredOrdinaryMf
  apply Finset.sum_congr rfl
  intro u _
  dsimp only
  split
  · unfold actualOrdinaryMfPhysicalPath actualPrescribedGaugePathCoefficient
    split
    · rename_i hu
      let p:=canonicalRoute (registeredMixedDisplacement step.L (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)) (boundedLiftVector R u))
      have he:=gaugeTransportEntryActualReads U V x p ca cb (fun l hl=>h l (Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,by
        dsimp only
        rw [if_pos hu]
        exact List.mem_toFinset.mpr hl⟩))
      rw [show p=canonicalRoute (registeredMixedDisplacement step.L (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)) (boundedLiftVector R u)) from rfl] at he
      rw [he]
    · rfl
  · rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalGaugeValueLocal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredMfValueLocal432
