import ChiralAlignment.Programme
import ChiralAlignment.Reverse

/-! Reverse comparison on the same list and the same programme. Both directions use the unchanged physical background. -/

noncomputable section

open Filter Topology Set Function
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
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

theorem restore_readings (h : AxialCurrent.DottedOpen P op D X n o) (g : Grid D) (ren : OneMap.Renorm X D)
    (choice : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    ∀ G t, Theories P op n o G t →
      LatticeFacts (withLimit P t) ⟨opsOf op,G⟩ → Input (withLimit P t) n := by
  have b := AxialCurrent.assemble h g ren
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
  exact readings_of_two l a.chosen a.named li mir a.supplied.charges w lr q.current
    (h.stressWard G t a) (h.shortDistanceFrame G t a) (h.charged G t a) (h.twoMultiplet G t a l)

theorem measured (h : AxialCurrent.DottedOpen P op D X n o) (g : Grid D) (ren : OneMap.Renorm X D)
    (choice : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    CalibratedOpen P op D X n o :=
  { h.toDottedData with
    measuredLaw := restore_readings h g ren choice li q
    massComparison := h.massComparison
    contact := h.contact }

theorem programme_iff (g : Grid D) (ren : OneMap.Renorm X D)
    (choice : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    CalibratedOpen P op D X n o ↔ AxialCurrent.DottedOpen P op D X n o :=
  ⟨fun h => previous h g ren choice li q,fun h => measured h g ren choice li q⟩

theorem zero_iff (g : Grid D) (ren : OneMap.Renorm X D)
    (choice : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) (z : Massless P D o) :
    CalibratedZero P op D X n o ↔ AxialCurrent.DottedZero P op D X n o := by
  constructor
  · intro h
    exact ⟨(previous (h.on_zero z) g ren choice li q).toDottedData,h.contactZero⟩
  · intro h
    exact ⟨(measured (h.on_zero z) g ren choice li q).toCalibratedData,h.contactZero⟩

end ChiralAlignment

#print axioms ChiralAlignment.restore_readings
#print axioms ChiralAlignment.measured
#print axioms ChiralAlignment.programme_iff
#print axioms ChiralAlignment.zero_iff
