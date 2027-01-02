import ActualFirstMeasuredChildQ3Rebind432
import ActualStationaryC3C4PriorFromUniversalCover432

/-! Actual FIRST fixed-special universal cover producer. Uses
the genuine original -1 complete patch and actual physical
stationary child residual, not the old bare-only initial tree.
The companion proof supplies the true universal rooted limits,
Ward and explicit coupled lift. Native source candidate pending
actual original import closure. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open scoped BigOperators Topology
open Filter

abbrev ActualFirstChildPatchSlot432(step:ActualOrdinaryHistoryStep):=
  ActualFixedPatchSlot ((step.J+3)*step.L-1)

/-- One original fixed stage at every growing period, with its
actual raw/soft ratio and exact full rooted stationary reference
table, not arbitrary finite coefficients. The geometry fields
below pin the actual complete -1 patch membership/lift. The full
original physical center/root/axis/order receipts belong to the
protected reference constructor and must remain the same
translated physical records. -/
structure ActualFirstChildMeshFamily432(step:ActualOrdinaryHistoryStep) where
  output:ℕ→ℕ+
  fine:ℕ→ℕ+
  grows:Tendsto (fun i=>(output i).val) atTop atTop
  ratio:∀i,(fine i).val=step.L*(output i).val
  cutN:∀i,Paper.Lattice (fine i)
  cutOut:∀i,Paper.Lattice (output i)
  Ucopy:∀i,Paper.GaugeField (fine i*2)
  table:∀i,ActualFirstProtectedReferenceTable432 (fine i) (output i)
    (I:=ActualFirstChildPatchSlot432 step) step (ratio i) (cutN i) (cutN i+1) (Ucopy i)
  tree:∀i,ActualStationaryPaperTree (fine i*2)
  exactLift:∀i h b,((table i).data h b).lift =
    actualFixedPatchLift ((step.J+3)*step.L-1)
  exactRoot:∀i h b,((table i).data h b).r0 =
    actualFixedPatchRoot ((step.J+3)*step.L-1)
  exactMember:∀i h b,((table i).data h b).member =
    (ActualFirstExactQ2Core432.physicalActualOlderPatch step.L step.J step.hL).member

variable (step:ActualOrdinaryHistoryStep)(S:ActualFirstChildMeshFamily432 step)
variable (row:ActualOrdinaryRowConstants)

/-- Genuine anchored finite cubic polarization. The last direction
is the actual unit output link/color at zero; the previous
directions are true integer relative lifts. No volume divisor. -/
def actualFirstChildCoverC3Mesh432
    (z:Fin 2→Fin 4→ℤ)(a:Fin 3→Fin 4)(c:Fin 3→Fin 3)(i:ℕ):ℝ:=
  let z':Fin 2→Paper.Lattice (S.output i):=
    fun j μ=>(z j μ:ZMod (S.output i).val)
  let B:=fun j:Fin 3=>actualOrdinaryOutputUnit432 ((Fin.lastCases 0 z' j,a j),c j)
  actualFirstTableChildCubicPolarized432 step (S.ratio i) (S.cutN i) (S.cutOut i)
    (S.Ucopy i) (S.table i) (S.tree i) row B

def actualFirstChildUniversalC3_432
    (z:Fin 2→Fin 4→ℤ)(a:Fin 3→Fin 4)(c:Fin 3→Fin 3):ℝ:=
  limUnder atTop (actualFirstChildCoverC3Mesh432 step S row z a c)

/-- Same actual coupled universal lift and original H normalized
based-curvature record, fixed before subsequent nonlinear use. -/
def actualFirstChildPrior3FromMesh432 {M:ℕ+}:
    ActualClassicalC3CoverKey432 M×ActualStationaryHChannel→ActualOrdinaryClassicalC3Record M:=
  actualStationaryC3PriorFromCover432 (actualFirstChildUniversalC3_432 step S row)

/-- Actual fourth residual subtracts the FULL transported quartic
of precisely the newly generated universal C3 at this period,
not an unrelated supplied C3 function. -/
def actualFirstChildCoverC4Mesh432
    (z:Fin 3→Fin 4→ℤ)(a:Fin 4→Fin 4)(c:Fin 4→Fin 3)(i:ℕ):ℝ:=
  let z':Fin 3→Paper.Lattice (S.output i):=
    fun j μ=>(z j μ:ZMod (S.output i).val)
  let B:=fun j:Fin 4=>actualOrdinaryOutputUnit432 ((Fin.lastCases 0 z' j,a j),c j)
  let new3:=actualFirstChildPrior3FromMesh432 step S row (M:=S.output i)
  actualFirstTableChildQuarticPolarized432 step (S.ratio i) (S.cutN i) (S.cutOut i)
    (S.Ucopy i) (S.table i) (S.tree i) row new3 B

def actualFirstChildUniversalC4_432
    (z:Fin 3→Fin 4→ℤ)(a:Fin 4→Fin 4)(c:Fin 4→Fin 3):ℝ:=
  limUnder atTop (actualFirstChildCoverC4Mesh432 step S row z a c)

def actualFirstChildPrior4FromMesh432 {M:ℕ+}:
    ActualClassicalC4CoverKey432 M×ActualStationaryHChannel→ActualOrdinaryClassicalC4Record M:=
  actualStationaryC4PriorFromCover432 (actualFirstChildUniversalC4_432 step S row)

end Step17Source.Occupied.Marked
