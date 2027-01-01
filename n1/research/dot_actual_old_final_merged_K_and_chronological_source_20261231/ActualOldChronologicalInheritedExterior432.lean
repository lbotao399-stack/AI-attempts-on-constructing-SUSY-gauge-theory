import ActualOldMergedKSelectedFullReadRoster432
import ActualEvaluatedMarkedExteriorBank432

/-! Original Components §3 / Integrand §1 at subsequent old
chronological stages. Incoming E is NOT generally scalar:
each actual numbered E/K occurrence carries its original
evaluated marked exterior bank, and all external subsets
are multiplied with the actual Koszul/disjoint label rule.
The previous scalar E source is only literal startup.
No arbitrary replacement of actual ordered occurrence roster. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualThreeListArgumentMatrices948 XuGap.ActualExteriorCoefficientRead851
open Step17Source.Occupied.HardTwo
noncomputable section
variable {N M:ℕ+}{E S K Mark:Type}{mult:E→ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
variable [Fintype Mark][LinearOrder Mark]
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val))
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult)
variable (P:ActualOldMergedSelectedKRoster432 D K)

/-- Literal occurrence identities, not their evaluated
coefficients. Numbered E copies remain distinct. Optional
scalar occurrences and actual final K keys remain separate. -/
inductive ActualOldChronologicalInheritedKey432
  | oldE (e:{i:Σe:E,Fin(mult e) // i∈R.oldE})
  | optional (s:{i:S // i∈R.optionalS})
  | oldK (i:Fin P.keys.length)

/-- The precise original selected old component order. The
original whole external label order belongs to each bank;
the numbered E divisor is still outside the ordered product.
All actual selected occurrence identities appear exactly once. -/
structure ActualOldChronologicalInheritedOrder432 where
  keys:List (ActualOldChronologicalInheritedKey432 D R P)
  nodup:keys.Nodup
  complete:∀i:ActualOldChronologicalInheritedKey432 D R P,i∈keys

/-- Genuine old prior-stage bank as in original e^E times P:
E and K may carry arbitrary exterior letters and disjoint
external marked labels. Optional selected scalar occurs
only at the empty external subset here; a genuinely marked
optional factor must use its own registered bank separately. -/
structure ActualOldChronologicalInheritedBank432 where
  oldE:(Σe:E,Fin(mult e))→Finset Mark→OldInheritedExt432 N.val
  oldK:K→Finset Mark→OldInheritedExt432 N.val
  optional:S→ℂ

def ActualOldChronologicalInheritedBank432.entry
    (T:ActualOldChronologicalInheritedBank432 (N:=N)(E:=E)(S:=S)(K:=K)(Mark:=Mark)(mult:=mult)):
    ActualOldChronologicalInheritedKey432 D R P→Finset Mark→OldInheritedExt432 N.val
  | .oldE e=>T.oldE e.val
  | .oldK i=>T.oldK (P.keys.get i)
  | .optional s=>fun I=>if I=∅ then T.optional s.val • 1 else 0

/-- Literal original old occupied exterior label product on
the old single grid. The generic external-label donor is
unchanged; only the actual old signed physical slot type
is different from the doubled target's Paper Slot. -/
def actualOldChronologicalInheritedProduct432(odd:Mark→Bool):
    List (Finset Mark→OldInheritedExt432 N.val)→Finset Mark→OldInheritedExt432 N.val
  | []=>fun I=>if I=∅ then 1 else 0
  | A::rest=>actualEvaluatedExternalProduct odd A
      (actualOldChronologicalInheritedProduct432 odd rest)

def actualOldChronologicalInheritedSymbol432
    (O:ActualOldChronologicalInheritedOrder432 D R P)
    (T:ActualOldChronologicalInheritedBank432 (N:=N)(E:=E)(S:=S)(K:=K)(Mark:=Mark)(mult:=mult))
    (odd:Mark→Bool)(I:Finset Mark):OldInheritedExt432 N.val:=
  actualOldChronologicalInheritedProduct432 odd (O.keys.map (T.entry D R P)) I

/-- A true single canonical OLD basis coordinate after the
whole inherited external product. No unpermitted scalar
reduction of a later-stage old E. All selected external
labels and the true physical field letter order preserved. -/
def actualOldChronologicalInheritedBasisCoeff432
    (O:ActualOldChronologicalInheritedOrder432 D R P)
    (T:ActualOldChronologicalInheritedBank432 (N:=N)(E:=E)(S:=S)(K:=K)(Mark:=Mark)(mult:=mult))
    (odd:Mark→Bool)(I:Finset Mark)(A:Finset (SignedSlot (Slot N.val))):ℂ:=
  actualOutputCoefficient A (actualOldChronologicalInheritedSymbol432 D R P O T odd I)

end
end Step17Source.Occupied.Marked
