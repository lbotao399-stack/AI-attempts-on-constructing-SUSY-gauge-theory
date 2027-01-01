import ChiralAlignment.Ordinary
import AxialCurrent.Programme

/-! Restore exactly the preceding programme, deriving the flux test's comparison data from each given geometry and list. No universal witness or single subsequence is inserted across selections. -/

noncomputable section

open Filter Topology Set Function
open GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
open MagneticVacuum

open LatticeDag.BoundsSplit LatticeDag.Compact GoT.Theory LatticeDag.FieldNodes LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)
open FixedWords
namespace ChiralAlignment

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}
  {G : Selection P.R → Points} {t : Selection P.R → Mixture}

theorem recover (h : CalibratedOpen P op D X n o) (g : Grid D) (ren : OneMap.Renorm X D)
    (choice : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    ∀ G t, Theories P op n o G t →
      LatticeFacts (withLimit P t) ⟨opsOf op,G⟩ → AxialCurrent.TwoMultiplet (withLimit P t) := by
  have b := assemble h g ren
  have box := flux_formula b.basis (Energy.fluxFormula_of_half li.mirror.toMirrorNames h.fluxFormula)
  intro G t a l
  have rn := renorm_withLimit ren t
  have adj := adjoint_ops (P := withLimit P t) op G (ren.reflection 0)
  have u := h.latticeRotations G a.toWords choice box q.maps
  have lr : Recon.Quarter.LatticeRotations (P := withLimit P t) ⟨opsOf op,G⟩ :=
    ⟨u.quarter,u.reflected⟩
  have labels := Recon.Quarter.rotationsOnLabels lr (fun s => (l.rot s).covariant)
  have w := readings (P := withLimit P t) (o := fieldsOf o t)
    rn li b.near a.words labels l a.chosen a.named h.wardBeside
  have mir := mirrorNames_of_list l Recon.closedLeaves a.chosen adj rn a.named li.mirror.toMirrorNames
  exact supply l a.chosen a.named li mir w lr q.current
    (ChargeSquare.rotation_part (h.shortDistanceFrame G t a)) (h.measuredLaw G t a l)

theorem previous (h : CalibratedOpen P op D X n o) (g : Grid D) (ren : OneMap.Renorm X D)
    (choice : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    AxialCurrent.DottedOpen P op D X n o :=
  { h.toCalibratedData with
    twoMultiplet := recover h g ren choice li q
    massComparison := h.massComparison
    contact := h.contact }

theorem on_programme (h : CalibratedOpen P op D X n o) (g : Grid D) (ren : OneMap.Renorm X D)
    (choice : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    LatticeGap.Existence :=
  AxialCurrent.on_programme (previous h g ren choice li q) g ren choice li q

end ChiralAlignment

#print axioms ChiralAlignment.recover
#print axioms ChiralAlignment.previous
#print axioms ChiralAlignment.on_programme
