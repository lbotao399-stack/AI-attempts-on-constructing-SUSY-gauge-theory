import OriginalActualPhysicalGaugeCoefficientCore851
import OriginalActualNativeGroupedPathPrice851
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 800000
variable {n:ℕ}[NeZero n]
def actualOldSameLevelPossible432(R:ℕ)(x y:Site n):Prop:=
  ∃u:Fin 4→Fin (2*R+1),let p:=canonicalRoute (boundedLiftVector R u)
     p.length≤R ∧ endSigned x p=y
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
    have hTransport : signedTransport U x (canonicalRoute (boundedLiftVector R u)) =
        signedTransport V x (canonicalRoute (boundedLiftVector R u)) := by
      apply actualTransportReads U V x _
      intro e he
      apply h e
      unfold actualOldSameLevelEntryReads432
      apply Finset.mem_biUnion.mpr
      refine ⟨u,Finset.mem_univ _,?_⟩
      simpa [hcut] using he
    unfold gaugeTransportEntry
    rw [hTransport]
  · rfl

theorem actualOldSameLevelEntryStructuralZero432 {A B:Type}(F:FlatSymbol A B)
    (U:Config n)(R:ℕ)(x y:Site n)(a:A)(b:B)(ca cb:Fin 3)
    (h:¬actualOldSameLevelPossible432 R x y):
    actualCanonicalGaugeCoefficient F U R x y a b ca cb=0:=by
  classical
  unfold actualCanonicalGaugeCoefficient
  apply Finset.sum_eq_zero
  intro u hu
  dsimp
  have hcut:¬((canonicalRoute (boundedLiftVector R u)).length≤R ∧
      endSigned x (canonicalRoute (boundedLiftVector R u))=y):=fun hu=>h ⟨u,hu⟩
  simp [hcut]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldSameLevelEntryReadEq432
#print axioms Step17Source.Occupied.Marked.actualOldSameLevelEntryStructuralZero432
