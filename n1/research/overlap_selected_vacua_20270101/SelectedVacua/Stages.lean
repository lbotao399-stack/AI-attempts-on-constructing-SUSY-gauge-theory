import SelectedVacua.Return
import NativeStages.Supply

/-! Use the original maps on returning from the bounded layer tests. The two axes, including the choice made for the energy, never change. -/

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
open NativeWindow NativeStages

theorem on_stage (h : StageOpen P op D X n o) (g : Grid D) (r : OneMap.Renorm X D)
    (c : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    Family X := by
  obtain ⟨m,a,b⟩ := h.supply (respect r) q.maps
  exact Family.original a.2.2 (of_turn b ⟨g.pos,g.sites,g.cells⟩ (keep_renorm a r) c li (quarters m q))

theorem on_massless_stage (h : StageZero P op D X n o) (z : Massless P D o)
    (g : Grid D) (r : OneMap.Renorm X D) (c : Energy.Choice P.tr)
    (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    Family X := by
  obtain ⟨m,a,w,b⟩ := h.supply (respect r) q.maps z
  exact Family.original a.2.2
    (of_zero b w ⟨g.pos,g.sites,g.cells⟩ (keep_renorm a r) c li (quarters m q))

end SelectedVacua

#print axioms SelectedVacua.on_stage
#print axioms SelectedVacua.on_massless_stage
