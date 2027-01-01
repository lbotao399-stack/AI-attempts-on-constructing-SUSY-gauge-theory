import B7ActualOldOccupiedPostOuterArgumentAndGrade432
import B7ActualOldNativeCoarseSelectedPost432

/-! Direct occupied post graph coefficient on ONE actual held
A, with original finite current path shape unchanged. Actual
numeric per-geometry hull/argument/remote data are fixed before
graph selection. Profiles act on whole physical arguments and
full tensor, not independent color values. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
noncomputable section
variable {N M:ℕ+}{Read I R:Type}[Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)

/-- Exact current physical a, including tree-zero coordinates;
short actual complete regular argument list excludes true UF. -/
def actualOldOccupiedHeldFineLogVector432 (z:A.used→ℝ):(Link N.val×Fin 3)→ℝ:=
  actualHeldCoordinate A.w A.rows (Real.sqrt A.y)⁻¹
    (actualHeldCompletion A.used z A.unused)

theorem actualOldOccupiedHeldFineLogSource432(z:A.used→ℝ)(e:Link N.val)
    (hf:A.frozen e=false):
    A.rawNative z e=
      actualFrameExpGroup (fun c=>actualOldOccupiedHeldFineLogVector432 A z (e,c))*A.Ubar e:=by
  simp [ActualOrdinaryHeldPhysicalCoordinates.rawNative,actualHeldNativeField,
    actualOldOccupiedHeldFineLogVector432,hf]

/-- Structural post-path data on one actual geometric path.
All reads incl true failed decisions and original raw tests are
retained; numeric hull and all possible dependency support are
distinct. The actual original registry supplies len/cut,
remote and anchored hull; no sampled path filtering. -/
structure ActualOldOccupiedPostPhysicalGeometry432(N M:ℕ+) where
  cut len:ℕ
  remote:Bool
  hull:ActualOldOccupiedShortAxialHull432 N M
  args:List (ActualOldOccupiedOuterArgument432 N M)
  hard:Finset (Link N.val)
  remainingGood:Finset (Site N.val)

/-- Exact numerical short arguments and hard links read the
same A, including complete all-color Used positions. GoodSites
contains precisely the original still-required raw good tests
(not tests already paid by raw post coefficient). -/
def actualOldOccupiedPostHeldOuter432
    (L:ℕ)(V:Config M.val)(P:ActualOldOccupiedPostPhysicalGeometry432 N M)
    (χout:ℝ→ℝ)(rout:ℝ)(z:A.used→ℝ):ℝ:=
  actualOldOccupiedOuterProduct432 P.hull L V
    (actualOldOccupiedHeldFineLogVector432 A z) P.args χout rout

def actualOldOccupiedPostHeldHard432
    (P:ActualOldOccupiedPostPhysicalGeometry432 N M)
    (χhard:Link N.val→ℝ→ℝ)(z:A.used→ℝ):ℝ:=
  actualOldOccupiedHardProduct432 A χhard P.hard z

def actualOldOccupiedPostHeldRawGood432
    (P:ActualOldOccupiedPostPhysicalGeometry432 N M)(tIn:ℝ)(z:A.used→ℝ):Bool:=
  actualOldOccupiedIncomingGood432 (A.rawNative z) tIn P.remainingGood

variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K arate:ℝ)
variable (rX rVs:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin:ActualOldHistoryPhysicalStationary432 N)(Gout:ActualOldHistoryPhysicalStationary432 M)
variable (p:(A.used→ℝ)→ActualOldHistoryLocated432 N M)(ω:ℂ)
local notation "B" z=>actualOldOccupiedSymHeldFromLocated432 hs s cutF cutC η K arate
  rX rVs rC Gin Gout (actualNativeFieldToPaper N cutF (A.rawNative z)) (p z) ω
local notation "G" =>fun z=>(B z).graph
variable (idG:ActualHeldPhysicalPathIdentity G 0)
variable (keep:∀i j,Finset ((B 0).graph.Path i j))
local notation "D" =>actualPhysicalHeldFamily G 0 idG
  (actualCoarseCenteredSlot cutC) (actualCoarseCenteredSlot cutC) keep
variable (V:Config M.val)(χout:ℝ→ℝ)(rout tIn:ℝ)(χhard:Link N.val→ℝ→ℝ)
/-- Geometry depends on the unresolved actual geometric
path, before color resolution. Common external spin-fiber
geometry uses the previous true finite geometric keep. -/
variable (reg:∀i j:SpinSite M,keep i j→ActualOldOccupiedPostPhysicalGeometry432 N M)
variable (hF:∀z i j q,
  (p z).cutX=(actualOldOccupiedAxialLocated432 (reg i j q).hull s.L V
    (actualOldOccupiedHeldFineLogVector432 A z) cutF cutC).cutX)
variable (hC:∀z i j q,
  (p z).cutC=(actualOldOccupiedAxialLocated432 (reg i j q).hull s.L V
    (actualOldOccupiedHeldFineLogVector432 A z) cutF cutC).cutC)

/-- Same actual selected D path and physical endpoint reindex.
Move chosen raw path by its actual current structural idG;
then use literal graph path shape for axial analytic source.
No arbitrary protected coefficient callback. -/
def actualOldOccupiedOneUsedGraphProtected432
    (wave:ℂ)(z:A.used→ℝ)(i j:Slot M)(q:D.shape.Path i j):ℂ:=
  let u:=actualCoarseCenteredSlot cutC i
  let v:=actualCoarseCenteredSlot cutC j
  let P:=reg u.1 v.1 q
  let raw:=actualNativeFieldToPaper N cutF (A.rawNative z)
  let Q:=actualOldOccupiedGraphProtectedAtWave432 hs s cutF cutC η K arate
    rX rVs rC Gin Gout raw (p z) ω u.1 v.1
    (idG.shape z u.1 v.1 q.val) P.hull V
    (actualOldOccupiedHeldFineLogVector432 A z) (hF z u.1 v.1 q) (hC z u.1 v.1 q)
    (actualOldOccupiedPostBranch432 P.cut P.len P.remote)
    (actualOldOccupiedPostHeldOuter432 A s.L V P χout rout z)
    (actualOldOccupiedPostHeldHard432 A P χhard z)
    (actualOldOccupiedPostHeldRawGood432 A P tIn z) wave
  Q u.2 v.2

/-- One original full protected graph coefficient at actual
trial wave on the same original fixed finite shape. For the
graded proof use the exact separately numbered decomposition
of the coefficient, not an extra graph factor. -/
def actualOldOccupiedOneUsedGraphProtectedFamily432:
    ActualHeldPathFamily (A.used→ℝ) (Slot M) (Slot M):=
  {shape:=D.shape
   coeff:=actualOldOccupiedOneUsedGraphProtected432 A hs s cutF cutC η K arate
    rX rVs rC Gin Gout p ω idG keep V χout rout tIn χhard reg hF hC ω}

end
end Step17Source.Occupied.Marked

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01
noncomputable section
variable {N M:ℕ+}{I R:Type}[Fintype I][DecidableEq I][Fintype R]
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)

/-- Specialize the actual located family above to the original
single RHS current fixed physical sample, not an arbitrary p.
Vs and Us are the genuine independent ξ repaired arrays of the
same original sample, actual forest, raw field and fixed cuts. -/
def actualOldOccupiedPostSameRHSLocated432
    (s:ActualSmoothOccupiedStep)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (Vs:(A.used→ℝ)→Config N.val)(Us:Config M.val)(d0:ℝ)(χ:ℝ→ℝ)
    (forest:ActualAuxiliaryForestPaths N.val)(z:A.used→ℝ):ActualOldHistoryLocated432 N M:=
  actualOldHistoryLocateRHS432 s.L cutF cutC (A.rawNative z) (Vs z) Us d0 χ forest

end
end Step17Source.Occupied.Marked
