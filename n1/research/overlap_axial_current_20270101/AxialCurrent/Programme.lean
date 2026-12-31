import AxialCurrent.Ordinary
import MagneticVacuum.Selection
import PeriodicTests.Bound
import PeriodicTests.Selection
import PeriodicTests.Shift
import FixedWords.Ward
import AxialCurrent.Restore
import TraceSpin.Restore

/-! Adapted from TraceSpin.Programme at the pinned commit. Keep the same programme and derive the axial variation from the two remaining equations and a level bound. -/

noncomputable section
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
namespace AxialCurrent

open MagneticVacuum

open LatticeDag.BoundsSplit LatticeDag.Compact GoT.Theory LatticeDag.FieldNodes LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)
open FixedWords

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}
  {G : Selection P.R → Points} {t : Selection P.R → Mixture}

theorem magnetic_tests (h : DottedOpen P op D X n o) (b : Comparisons P D X o)
    (geo : Geometry P op o G) (a : Theories P op n o G t)
    (w : FixedWords.Readings (withLimit P t) ⟨opsOf op, G⟩) :
    PeriodicData (withLimit P t) ⟨opsOf op, G⟩ (auxOf X t) := by
  have f := geo.facts_at t
  have m : Xi.MassZero (auxOf X t) := b.zero
  have null := h.nullOnP G t a
  have der := Recon.periodicDerivative_of null f Recon.closedLeaves a.chosen
  have np := Recon.nullInP_of null f Recon.closedLeaves a.chosen w.words m
  have p : PeriodicTests.Pointwise (auxOf X t) := h.periodicEstimate
  exact ⟨PeriodicTests.periodic_bound p, PeriodicTests.limits_tests (P := withLimit P t) (X := auxOf X t) b.basis p,
    PeriodicTests.local_tests p (Recon.torusTranslation _) der, np, h.sameExpansion G t a⟩

/-- This is a construction statement for a single selected programme. -/
theorem on_programme (h : DottedOpen P op D X n o) (g : Grid D) (ren : OneMap.Renorm X D)
    (choice : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    LatticeGap.Existence := by
  have b := assemble h g ren
  obtain ⟨G, geo⟩ := reconstruct h b ren choice li q
  obtain ⟨t, a⟩ := realize h li geo
  have f := geo.facts_at t
  have rn := renorm_withLimit ren t
  have adj := adjoint_ops (P := withLimit P t) op G (ren.reflection 0)
  have labels : RotationsOnLabels (P := withLimit P t) ⟨opsOf op, G⟩ :=
    ⟨geo.labels.full_turn, geo.labels.reflected⟩
  have lr : Recon.Quarter.LatticeRotations (P := withLimit P t) ⟨opsOf op, G⟩ :=
    ⟨geo.rotations.quarter, geo.rotations.reflected⟩
  have w := readings (P := withLimit P t) (o := fieldsOf o t)
    rn li b.near geo.words.words labels f a.chosen a.named h.wardBeside
  have box := flux_formula b.basis (Energy.fluxFormula_of_half li.mirror.toMirrorNames h.fluxFormula)
  have three := restore (P := withLimit P t) (X := auxOf X t) rn li adj f
    a.chosen a.named a.supplied.charges w lr q.current (h.stressWard G t a) (h.shortDistanceFrame G t a)
    (h.charged G t a) (h.twoMultiplet G t a f)
  have four := TraceSpin.restore (P := withLimit P t) (X := auxOf X t) rn li adj f
    a.chosen a.named a.supplied.charges w lr q.current (h.stressWard G t a) (h.shortDistanceFrame G t a)
    three
  have half := MassScalar.restore (P := withLimit P t) (X := auxOf X t) choice box rn li adj f
    a.chosen a.named a.supplied w lr q.current (h.stressWard G t a) (h.shortDistanceFrame G t a)
    (h.sectorFreeLimit G t a) four
  exact ChargedWave.finish (P := withLimit P t) (X := auxOf X t)
    (selection (P := withLimit P t) (X := auxOf X t) b.basis h.signal) choice box rn li adj f
    a.chosen a.named a.supplied w lr q.current (h.stressWard G t a) half
    (h.shortDistanceFrame G t a) (h.expansionBound G t a)
    (h.charged G t a)
    (h.latticeCharge G t a) (h.sectorFreeLimit G t a) b.zero (magnetic_tests h b geo a w)

end AxialCurrent

#print axioms AxialCurrent.magnetic_tests
#print axioms AxialCurrent.on_programme
