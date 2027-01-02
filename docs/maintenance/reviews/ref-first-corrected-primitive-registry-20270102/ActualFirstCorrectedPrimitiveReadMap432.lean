import Step05ActualFirstLiteralRepairGuardRoster432
import B7ActualFirstVariableCorrectedHeldWick432
import Step05ActualCommonFineNativeReadLocal432

/-! Corrected actual W numerical map differs from raw X:
Vraw root routes plus Vstar own link and both repaired root
routes, actual coarse crossing. Complete original guards retained. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.Marked.CorrectedPair
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualCommonTreeGauge851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (L:ℕ)(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
variable (forest:ActualAuxiliaryForestPaths N.val)
variable (rawSubset:(Paper.Lattice N×Fin 4)→ActualOutputDecoratedRead N M)
variable (readVs:(Paper.Lattice N×Fin 4)→List (ActualOutputDecoratedRead N M))
variable (readC:(Paper.Lattice M×Fin 4)→List (ActualOutputDecoratedRead N M))
variable (guardsW:(Paper.Lattice N×Fin 4)→List (ActualOutputDecoratedRead N M))

/-- commonFine's repaired read list is own positive stored
MID link plus both original signed same-root routes.
Use the actual Q_h(UfineStar) reader, not raw MID read. -/
def actualFirstCompatibleWVsLinks432(e:Paper.Lattice N×Fin 4):List (Paper.Lattice N×Fin 4):=
  (commonFineClippedReads432 (actualAuxiliaryCommonForest forest)
    ((siteEquiv N cutN).symm e.1,e.2)).map (fun l=>(siteEquiv N cutN l.1,l.2))

def actualFirstCompatibleWReadMap432(e:Paper.Lattice N×Fin 4):List (ActualOutputDecoratedRead N M):=
  rawSubset e::((actualFirstCompatibleWVsLinks432 cutN forest e).flatMap readVs++
    (match actualFirstXCoarseDependency432 L cutN cutOut e with
    | none=>[]
    | some q=>readC q)++guardsW e)

/-- Every actual repaired-link decoder on the common path
survives the corrected W read, even if numerical plateau
W=X is known on that path. -/
theorem actualFirstCompatibleWVsReadMem432(e l:Paper.Lattice N×Fin 4)
    (d:ActualOutputDecoratedRead N M)(hl:l∈actualFirstCompatibleWVsLinks432 cutN forest e)
    (hd:d∈readVs l):
    d∈actualFirstCompatibleWReadMap432 L cutN cutOut forest rawSubset readVs readC guardsW e:=by
  simp only [actualFirstCompatibleWReadMap432,List.mem_cons,List.mem_append,List.mem_flatMap]
  exact Or.inr (Or.inl (Or.inl ⟨l,hl,hd⟩))

end Step17Source.Occupied.Marked
