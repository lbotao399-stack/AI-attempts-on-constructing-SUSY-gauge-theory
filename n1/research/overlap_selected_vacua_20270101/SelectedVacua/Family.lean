import SelectedVacua.Refinement

/-! Every ordinary limit on any surviving pair of axes can be used. A full signal is needed only to obtain at least one such pair. -/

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
open IndexRoot

structure Family (X : Xi.Auxiliary P) : Prop where
  thin : Refinable P.R
  realize : Detected X
  signal : Signal X

theorem make_family (h : LatticeCharacter.CharacterOpen P op D X n o) (g : Grid D)
    (r : OneMap.Renorm X D) (c : Energy.Choice P.tr)
    (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    Family X := by
  have b := LatticeCharacter.assemble h g r
  exact ⟨refinement (P := P) b.basis,detected_on h g r c li q,h.signal⟩

theorem of_turn (h : TurnOpen P op D X n o) (g : Grid D) (r : OneMap.Renorm X D)
    (c : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    Family X :=
  make_family h.character g r c li q

theorem of_zero (h : TurnZero P op D X n o) (z : Massless P D o)
    (g : Grid D) (r : OneMap.Renorm X D) (c : Energy.Choice P.tr)
    (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    Family X :=
  make_family (h.character.on_zero z) g r c li q

end SelectedVacua

#print axioms SelectedVacua.make_family
#print axioms SelectedVacua.of_turn
#print axioms SelectedVacua.of_zero
