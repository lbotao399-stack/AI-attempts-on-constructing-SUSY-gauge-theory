import FrameRotations.Points
import ChiralAlignment.Previous

/-! At every choice of the smooth point functions and theories, reconstruct the earlier law on those same inputs. The late measurements receive the proved charge square. -/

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

theorem restore_at (h : StagedOpen P op D X n o) (g : Grid D) (ren : OneMap.Renorm X D)
    (choice : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    ∀ G t, Theories P op n o G t → RingSplit.ShortDistanceFrame freeM (withLimit P t) := by
  have b := assemble h g ren
  intro G t a
  have geo := all_points h b ren choice li q G a.toWords
  have f := geo.facts_at t
  have rn := renorm_withLimit ren t
  have adj := adjoint_ops (P := withLimit P t) op G (ren.reflection 0)
  have labels : RotationsOnLabels (P := withLimit P t) ⟨opsOf op, G⟩ :=
    ⟨geo.labels.full_turn, geo.labels.reflected⟩
  have lr : Recon.Quarter.LatticeRotations (P := withLimit P t) ⟨opsOf op, G⟩ :=
    ⟨geo.rotations.quarter, geo.rotations.reflected⟩
  have w := readings (P := withLimit P t) (o := fieldsOf o t)
    rn li b.near a.words labels f a.chosen a.named h.wardBeside
  have mir := mirrorNames_of_list f Recon.closedLeaves a.chosen adj rn a.named li.mirror.toMirrorNames
  exact from_stage f a.chosen a.named li.dims mir a.supplied.charges w lr q.current
    (h.stressWard G t a) (h.stagedFrame G t a) (h.measuredLaw G t a f)

theorem previous (h : StagedOpen P op D X n o) (g : Grid D) (ren : OneMap.Renorm X D)
    (choice : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    ChiralAlignment.CalibratedOpen P op D X n o :=
  { h.toStagedData with
    shortDistanceFrame := restore_at h g ren choice li q
    massComparison := h.massComparison
    contact := h.contact }

theorem on_programme (h : StagedOpen P op D X n o) (g : Grid D) (ren : OneMap.Renorm X D)
    (choice : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    LatticeGap.Existence :=
  ChiralAlignment.on_programme (previous h g ren choice li q) g ren choice li q

end FrameRotations

#print axioms FrameRotations.restore_at
#print axioms FrameRotations.previous
#print axioms FrameRotations.on_programme
