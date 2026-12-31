import ActualFlagshipBareJointP4Physical432
import ActualOrdinaryPhysicalStationaryRectangle432
import ActualStationaryC3C4PriorFromUniversalCover432

/-! Actual ordinary-only combined chronological C3/C4 source
on the literal ideal stationary rectangle. Fine/outer periods
are the admitted same-scale grows; the patch and read are
constructed by the actual rectangle rather than independently
provided. The true pre-period cover identification remains a
mathematical source theorem, not a property of limUnder alone. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Filter
open scoped BigOperators Matrix Topology
variable {N M:ℕ+}

abbrev ActualFlagshipC4LiftedBank432 :=
  (Fin 3→Fin 4→ℤ)→(Fin 4→ActualStationaryPlane)→(Fin 4→Fin 3)→ℝ

structure ActualFlagshipBareRectangleMeshFamily432 (step:ActualOrdinaryHistoryStep) where
  fine:ℕ→ℕ+
  coarse:ℕ→ℕ+
  scale:∀i,(fine i).val=step.L*(coarse i).val
  grows:Tendsto (fun i=>(coarse i).val) atTop atTop
  cutF:∀i,Paper.Lattice (fine i)
  cutC:∀i,Paper.Lattice (coarse i)
  order:∀i,Paper.Lattice (coarse i)→FrameOrder

def actualFlagshipBareRectData432 (step:ActualOrdinaryHistoryStep)
    (S:ActualFlagshipBareRectangleMeshFamily432 step)(i:ℕ):
    ActualOrdinaryStationaryPredictorData (S.fine i) (S.coarse i) step.L step.J
      (ActualOrdinaryStationaryRectangle432 step):=
  actualOrdinaryStationaryRectangleData432 step (S.scale i) (S.cutC i) (S.order i)

def actualFlagshipBareRectRead432 (step:ActualOrdinaryHistoryStep)
    (S:ActualFlagshipBareRectangleMeshFamily432 step)(i:ℕ):
    ActualOrdinaryJointPatchRead432 step (actualFlagshipBareRectData432 step S i) (S.cutF i):=
  actualOrdinaryStationaryRectangleRead432 step (S.scale i) (S.cutC i) (S.cutF i) (S.order i)

def actualFlagshipBareRectC3MeshRead432
    (hs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(S:ActualFlagshipBareRectangleMeshFamily432 step)
    (old3:ActualFlagshipC3LiftedBank432)
    (z:Fin 2→Fin 4→ℤ)(a:Fin 3→Fin 4)(c:Fin 3→Fin 3)(i:ℕ):ℝ:=
  let z':Fin 2→Paper.Lattice (S.coarse i):=fun j μ=>(z j μ:ZMod (S.coarse i).val)
  actualFlagshipBareNextCubicPolarized432 hs step row (actualFlagshipBareRectData432 step S i)
    (S.cutF i) old3
    (actualOrdinaryOutputUnit432 ((z' 0,a 0),c 0))
    (actualOrdinaryOutputUnit432 ((z' 1,a 1),c 1))
    (actualOrdinaryOutputUnit432 ((0,a 2),c 2))

def actualFlagshipBareRectChildC3Lifted432
    (hs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(S:ActualFlagshipBareRectangleMeshFamily432 step)
    (old3:ActualFlagshipC3LiftedBank432):ActualFlagshipC3LiftedBank432:=
  actualStationaryC3LiftedCover432
    (fun z a c=>limUnder atTop (actualFlagshipBareRectC3MeshRead432 hs step row S old3 z a c))

/-- The freshly produced exact child C3 contributes its FULL
transported fourth coefficient at the same output period,
not its leading cubic and not a newly fitted bank. -/
def actualFlagshipBareRectNextC4Residual432
    (hs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(S:ActualFlagshipBareRectangleMeshFamily432 step)
    (old3:ActualFlagshipC3LiftedBank432)(old4:ActualFlagshipC4LiftedBank432)
    (new3:ActualFlagshipC3LiftedBank432)(i:ℕ)(B:FirstStationaryPotential (S.coarse i)):ℝ:=
  actualFlagshipBareJointOutputQuartic432 hs step row
    (actualFlagshipBareRectData432 step S i) (S.cutF i)
    (actualFlagshipBareRectRead432 step S i)
    (actualClassicalC3NextPrior432 (M:=S.fine i) old3)
    (actualClassicalC4NextPrior432 (M:=S.fine i) old4) B-
    actualFlagshipBareOutputBaseQuartic432 hs step row B-
    actualOrdinaryClassicalC3QuarticComplete432
      (actualClassicalC3NextPrior432 (M:=S.coarse i) new3) B

def actualFlagshipBareRectC4MeshRead432
    (hs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(S:ActualFlagshipBareRectangleMeshFamily432 step)
    (old3:ActualFlagshipC3LiftedBank432)(old4:ActualFlagshipC4LiftedBank432)
    (new3:ActualFlagshipC3LiftedBank432)
    (z:Fin 3→Fin 4→ℤ)(a:Fin 4→Fin 4)(c:Fin 4→Fin 3)(i:ℕ):ℝ:=
  let z':Fin 3→Paper.Lattice (S.coarse i):=fun j μ=>(z j μ:ZMod (S.coarse i).val)
  let B:=fun j:Fin 4=>actualOrdinaryOutputUnit432 ((Fin.lastCases 0 z' j,a j),c j)
  let R:=actualFlagshipBareRectNextC4Residual432 hs step row S old3 old4 new3 i
  (∑ K:Finset (Fin 4),(-1:ℝ)^(4-K.card)*R (∑ j∈K,B j))/24

def actualFlagshipBareRectChildC4Lifted432
    (hs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(S:ActualFlagshipBareRectangleMeshFamily432 step)
    (old3:ActualFlagshipC3LiftedBank432)(old4:ActualFlagshipC4LiftedBank432)
    (new3:ActualFlagshipC3LiftedBank432):ActualFlagshipC4LiftedBank432:=
  actualStationaryC4LiftedCover432
    (fun z a c=>limUnder atTop (actualFlagshipBareRectC4MeshRead432 hs step row S old3 old4 new3 z a c))

end Step17Source.Occupied.Marked
