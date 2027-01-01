import FrameRotations.Programme

/-! Both programmes are equivalent with the original grid, choice, renormalization and list. At mass zero keep the actual contact premise. -/

noncomputable section

open Filter Topology Set Function
open GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
open MagneticVacuum

open LatticeDag.BoundsSplit LatticeDag.Compact GoT.Theory LatticeDag.FieldNodes LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)
open FixedWords
namespace FrameRotations

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}
  {G : Selection P.R → Points} {t : Selection P.R → Mixture}

theorem replace_frame (h : ChiralAlignment.CalibratedOpen P op D X n o) :
    StagedOpen P op D X n o :=
  { h.toCalibratedData with
    stagedFrame := fun G t a => staged (h.shortDistanceFrame G t a)
    massComparison := h.massComparison
    contact := h.contact }

theorem programme_iff (g : Grid D) (ren : OneMap.Renorm X D)
    (choice : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    StagedOpen P op D X n o ↔ ChiralAlignment.CalibratedOpen P op D X n o :=
  ⟨fun h => previous h g ren choice li q,replace_frame⟩

theorem zero_iff (g : Grid D) (ren : OneMap.Renorm X D)
    (choice : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n)
    (m : Massless P D o) :
    StagedZero P op D X n o ↔ ChiralAlignment.CalibratedZero P op D X n o :=
  ⟨fun h => ⟨(previous (h.on_zero m) g ren choice li q).toCalibratedData,h.contactZero⟩,
    fun h => ⟨(replace_frame (h.on_zero m)).toStagedData,h.contactZero⟩⟩

end FrameRotations

#print axioms FrameRotations.replace_frame
#print axioms FrameRotations.programme_iff
#print axioms FrameRotations.zero_iff
