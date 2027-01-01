import ActualOldNumericalAxialArgumentMeasurable432
import B7ActualOldChronologicalOneUsedSymHeld432
import ActualFrameExpScalarAndChord432

/-! Actual short occupied analytic proof fill. Use original axial
physical b and rotated held a, zero outside genuine numerical
hull, then V=exp(b) and U=exp(a) centeredReplica(V). No clipping
or independently repaired field inside this numerical germ.
True full original protected arguments/chart/axis receipts and
intact equality are separate. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01
  ActualNativeSignedPathStokes948 ActualNativeSignedRootedPredictor851
  ActualReplicaPlaquette851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

/-- All genuine numbered argument/read hull positions for one
actual geometric short occupied source. The sets here are
numerical hull, not full integration/selection support. -/
structure ActualOldOccupiedShortAxialHull432 (N M:ℕ+) where
  anchor:Site M.val
  route:Site M.val→List Step
  coarse:Finset (Link M.val)
  fine:Finset (Link N.val)

variable (h:ActualOldOccupiedShortAxialHull432 N M)
variable (L:ℕ)(V:Config M.val)(a:Link N.val×Fin 3→ℝ)

def actualOldOccupiedAxialFilledCoarse432:Config M.val:=
  fun e=>if e∈h.coarse then
    actualFrameExpGroup (actualOldNumericalAxialB432 h.anchor h.route V e) else 1

def actualOldOccupiedAxialFilledFineLog432(e:Link N.val)(c:Fin 3):ℝ:=
  if e∈h.fine then actualOldNumericalRotatedA432 L h.anchor h.route V a e c else 0

def actualOldOccupiedAxialFilledFine432:Config N.val:=
  fun e=>actualFrameExpGroup (actualOldOccupiedAxialFilledFineLog432 h L V a e)*
    centeredReplica L (actualOldOccupiedAxialFilledCoarse432 h V) e

theorem actualOldOccupiedAxialFilledFineOutside432(e:Link N.val)(he:e∉h.fine):
    actualOldOccupiedAxialFilledFineLog432 h L V a e=0:=by
  funext c
  simp [actualOldOccupiedAxialFilledFineLog432,he]

/-- Coarse and fine physical axes are exactly the current old
original centered coordinate chart, not a second cut. Vstar
is set to the same unmasked fine only for this short analytic
occupied graph/closed-scalar worker; never replaces the actual
independent P1 in raw/region/Wick comparison. -/
def actualOldOccupiedAxialLocated432(cutF:Paper.Lattice N)(cutC:Paper.Lattice M):
    ActualOldHistoryLocated432 N M:=
  let Ux:=actualCenteredFineField N L cutF
    (actualNativeFieldToPaper N cutF (actualOldOccupiedAxialFilledFine432 h L V a))
  let Vx:=actualCenteredCoarseField M cutC
    (actualNativeFieldToPaper M cutC (actualOldOccupiedAxialFilledCoarse432 h V))
  ⟨Ux,Ux,Vx,actualCenteredFineCut N L cutF,actualCenteredCoarseCut M cutC⟩

/-- Inverse axial frame on the ORIGINAL full two-leg color
matrix, before its numerical output color component is selected. -/
def actualOldOccupiedAxialUndoColor432(x y:Site M.val)(A:ActualColorBlock):ActualColorBlock:=
  fun c d=>∑i:Fin 3,∑j:Fin 3,
    (adjColor ((actualOldNumericalAxialFrame432 h.anchor h.route V x)⁻¹) c i:ℂ)*
       A i j*(adjColor (actualOldNumericalAxialFrame432 h.anchor h.route V y) j d:ℂ)

variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K arate:ℝ)
variable (readX readVs:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin:ActualOldHistoryPhysicalStationary432 N)(Gout:ActualOldHistoryPhysicalStationary432 M)

/-- EXACT same original Sym numerical graph+contour code as
the ordinary RHS worker, parameterized only by an actual
located physical field. No independently fitted new G/I. -/
def actualOldOccupiedSymHeldFromLocated432
    (rawFine:Paper.GaugeField N)(p:ActualOldHistoryLocated432 N M)(wave:ℂ):
    ActualOldHistoryHeldBundle432 N M Read:=
  let rX:=readX ∘ actualCenteredFineRead N s.L cutF
  let rVs:=readVs ∘ actualCenteredFineRead N s.L cutF
  let rC:=readC ∘ actualCenteredCoarseRead M cutC
  let g0:=Gin.incomingBank s p.X p.cutX rX arate
  let g1:=Gout.bank p.Ustar p.cutC rC s.L arate
  let W:=actualOldHistorySymSharpWickExplicit432 hs s p.X p.Vstar p.Ustar p.cutX p.cutC η K arate
    rX rVs rC g0 wave
  let D:=actualOldHistorySymGraphExplicit432 hs s p.X p.Ustar p.cutX p.cutC η K arate rX rC g0 g1 wave
  let P:=actualOldHistorySymContourExplicit432 hs s p.X p.Ustar p.cutX p.cutC η K arate rX rC g0 wave
  let P0:=actualOldHistorySymContourExplicit432 hs s (fun _=>1) (fun _=>1)
    p.cutX p.cutC η K arate rX rC (g0.scale 0) wave
  let uP:=actualOldHistorySymCompressionResolventBetweenIso432 hs s p.X (fun _=>1)
    p.Ustar (fun _=>1) p.cutX p.cutC η K arate rX rX rC rC g0 (g0.scale 0)
    ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ wave wave 0 0
  ⟨rawFine,p,W,D,P,P0,fun i=>uP.shape i i⟩

theorem actualOldOccupiedLocatedRHSSame432
    (U Vs:Config N.val)(Us:Config M.val)(d0:ℝ)(χ:ℝ→ℝ)
    (forest:ActualAuxiliaryForestPaths N.val)(wave:ℂ):
    actualOldHistorySymHeldFromRHS432 hs s cutF cutC η K arate readX readVs readC
      Gin Gout U Vs Us d0 χ forest wave=
      actualOldOccupiedSymHeldFromLocated432 hs s cutF cutC η K arate readX readVs readC
        Gin Gout (actualNativeFieldToPaper N cutF U)
        (actualOldHistoryLocateRHS432 s.L cutF cutC U Vs Us d0 χ forest) wave:=rfl

/-- One actual genuine root hull, one actual full held field's
axial argument vector, same actual measured history and trial
wave; the analytic bank changes only the physical numerical
field. Its full original per-label strict support equality,
true χout and read closure are separately registered. -/
def actualOldOccupiedAxialSymHeld432(wave:ℂ):ActualOldHistoryHeldBundle432 N M Read:=
  actualOldOccupiedSymHeldFromLocated432 hs s cutF cutC η K arate readX readVs readC
    Gin Gout (actualNativeFieldToPaper N cutF (actualOldOccupiedAxialFilledFine432 h s.L V a))
    (actualOldOccupiedAxialLocated432 h s.L V a cutF cutC) wave

end
end Step17Source.Occupied.Marked
