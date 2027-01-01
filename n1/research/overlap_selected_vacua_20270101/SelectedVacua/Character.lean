import SelectedVacua.Programme
import LatticeCharacter.Programme
import IndexRoot.Inputs

/-! Use the local quarter turn on the chosen fields, with the index on its support. Keep the original theory and programme arguments. -/

noncomputable section

open Filter Topology Set Function
open scoped InnerProductSpace
open GoT GoT.Theory LatticeGap MeasureTheory
namespace SelectedVacua

open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact
open MagneticVacuum GoT.Theory LatticeGap.Xi LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {op : Selection P.R → Moves} {D : Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}
open LatticeCharacter IndexRoot

theorem detected_on (h : CharacterOpen P op D X n o) (g : Grid D) (r : OneMap.Renorm X D)
    (c : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    Detected X := by
  have f := LatticeCharacter.previous h g r c li q
  have b := FrameRotations.previous f g r c li q
  exact from_programme (ChiralAlignment.previous b g r c li q) g r c li q

theorem on_turn (h : TurnOpen P op D X n o) (g : Grid D) (r : OneMap.Renorm X D)
    (c : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    Detected X :=
  detected_on h.character g r c li q

theorem on_zero (h : TurnZero P op D X n o) (z : Massless P D o)
    (g : Grid D) (r : OneMap.Renorm X D) (c : Energy.Choice P.tr)
    (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    Detected X :=
  detected_on (h.character.on_zero z) g r c li q

end SelectedVacua

#print axioms SelectedVacua.detected_on
#print axioms SelectedVacua.on_turn
#print axioms SelectedVacua.on_zero
