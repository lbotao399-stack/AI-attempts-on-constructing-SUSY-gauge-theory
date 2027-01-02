import ActualCorrectedCurrentProfilesJan02
import ActualStationaryCenteredIncidenceCandidateJan02
import B7ActualOldAffineCurrentWindowPhysicalRead432

/-! The actual numeric packet (extra guards omitted) already has
separate raw, held, matrix-only columns and standardized z roles.
Choose only actual active fine inputs and z positions as short
rotated-a variables, never matrix-only columns. The copied crossing
decoder and fixed axial paths give literal held read completion.
Source candidate; native check pending. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.NativeSchwartz XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualStationarySignedAxialIncidence432
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators

variable {N M : ℕ+} {I : Type}
  [Fintype I] [DecidableEq I]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local notation "Packet" => ActualOldCurrentReadPacket432 N.val M.val I
variable (w : Windows I (Link N.val × Fin 3))
variable (active : Link N.val → Bool)

def actualCorrectedProfileFineArgsJan02 (P : Packet) : Finset (Link N.val) :=
  (P.raw.filter fun e => active e = true) ∪ P.z.image (fun i => (w.loc i).1)

/-- All physical a arguments have all three coordinate colors
even if the original numerical row reads a single coordinate.
Actual existing raw U reads already require those coordinates. -/
def actualCorrectedProfileFineColumnsJan02 (P : Packet) :
    Finset (Link N.val × Fin 3) :=
  (actualCorrectedProfileFineArgsJan02 w active P).product Finset.univ

variable (step : ActualOrdinaryHistoryStep)

/-- Original copied crossing decoder on literal raw U arguments.
P.held already contains copied-only row/mean/Qbar dependencies.
Do not add a new raw read for an existing standardized a slot. -/
def actualCorrectedProfileCoarseArgsJan02 (P : Packet) : Finset (Link M.val) :=
  P.held ∪ actualOldCopiedActualCoarseRead432 (M:=M) step P.raw

/-- The actual canonical centered axial paths on the current
coarse torus. A short rectangle supplies the genuine no-winding
lift proof; do not use this short worker on a winding route. -/
def actualCorrectedProfileAxialReadsJan02 (root : Site M.val)
    (C : Finset (Link M.val)) : Finset (Link M.val) :=
  C.biUnion fun e =>
    (actualRouteReads root (centeredAxisRoute root e.1)).toFinset ∪
    (actualRouteReads root (centeredAxisRoute root (advance e.1 e.2))).toFinset

def actualCorrectedProfileAxialFrameJan02 (V : Config M.val)
    (root x : Site M.val) : SU2 :=
  signedTransport V root (centeredAxisRoute root x)

/-- Exact pregraph additional reads for the profile itself.
The caller must first extend by full original padded column-source
packets for the true fine profile columns. That finite one-shot
extension has no additional standardized z. A frame path is a
held read, not itself a new formal independent log argument. -/
def actualCorrectedProfileExtraJan02
    (root : Site M.val) (P : Packet) : Packet :=
  let F := actualCorrectedProfileFineArgsJan02 w active P
  let C := actualCorrectedProfileCoarseArgsJan02 step P
  { held := C ∪ actualCorrectedProfileAxialReadsJan02 root C
    columns := actualCorrectedProfileFineColumnsJan02 w active P
    z := actualOldCurrentPhysicalCoordinateUsed432 w F }

/-- No profile fine variables arise from matrix-only columns.
In particular a genuine no-frozen selected mean row or determinant
whose numeric packet has z empty and raw empty needs only b.
Do not use this equality as a proof that any actual guard passes. -/
theorem actualCorrectedProfileFineArgsEmptyJan02
    (P : Packet) (hr : P.raw = ∅) (hz : P.z = ∅) :
    actualCorrectedProfileFineArgsJan02 w active P = ∅ := by
  simp [actualCorrectedProfileFineArgsJan02,hr,hz]

end Step17Source.Occupied.Marked
