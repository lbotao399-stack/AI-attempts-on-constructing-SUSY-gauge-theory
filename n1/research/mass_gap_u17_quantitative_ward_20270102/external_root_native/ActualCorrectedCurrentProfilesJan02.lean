import B7ActualOldOneUsedOptionalHaar432
import B7ActualOldCurrentGaugeCorePhysicalReads432
import B7ActualOldOptionalCurrentPhysicalReadDispatcher432
import OriginalActualChosenSeedSector851

/-! Source candidate for the current physical short/hard profiles on
the actual common HeldPhysicalCoordinates, not the legacy measured
row state. The caller supplies the literal ordered axial route and
complete original argument/guard closure, before master selection.
No arbitrary numerical profile callbacks, no native replay claimed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.NativeSchwartz XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
  XuGap.ActualNativeCurvatureChord851
open scoped BigOperators
variable {N M : ℕ+} {I RR : Type}
  [Fintype I] [DecidableEq I] [Fintype RR]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩

/-- The original hard cutoff has twice the actual broad radius.
This is one on the full support of the unaltered broad profile,
not just its plateau. -/
def actualCorrectedHardLinkProfileJan02
    (A : ActualOrdinaryHeldPhysicalCoordinates N I RR)
    (χ : ℝ → ℝ) (cchart t : ℝ)
    (z : A.used → ℝ) (e : Link N.val) : ℝ :=
  smallProfile χ (2 * (cchart * t)) (actualOldOneUsedLinkRadius432 A z e)

/-- Only actual regular HARD arguments, retaining physical stored
links even if read in a negative test. Tree and frozen arguments
do not have this local regular displacement. -/
def actualCorrectedHardReadProfileJan02
    (A : ActualOrdinaryHeldPhysicalCoordinates N I RR)
    (χ : ℝ → ℝ) (cchart t : ℝ)
    (active : Link N.val → Bool) (rawHard : Finset (Link N.val))
    (z : A.used → ℝ) : ℝ :=
  ∏ e ∈ rawHard.filter (fun e => active e = true),
    actualCorrectedHardLinkProfileJan02 A χ cchart t z e

/-- SU(2) principal class angle in the actual chord convention,
used only on the strict chart. This is the norm of the actual
three-color logarithm, not a componentwise logarithm. -/
def actualCorrectedPrincipalLogRadiusJan02 (U : SU2) : ℝ :=
  2 * Real.arcsin (chord U / 2)

/-- Axial frame endpoint product: g must be the literal fixed
root-to-site signed path transport in raw V. No repaired Us. -/
def actualCorrectedAxialRadiusJan02
    (V : Config M.val) (g : Site M.val → SU2)
    (e : Link M.val) : ℝ :=
  actualCorrectedPrincipalLogRadiusJan02
    (g e.1 * V e * (g (advance e.1 e.2))⁻¹)

/-- The actual per-argument short protector: one factor for every
whole physical coarse b and fine rotated a in the selected common
geometric short hull. The adjoint SU(2) rotation preserves the norm,
so the fine radius can be evaluated from the SAME A,w,z directly.
The input lists are the literal numerical argument occurrences,
including copied crossing links; the pregraph read closure also
contains their axial paths and every guard/negative test. -/
def actualCorrectedShortProfileJan02
    (A : ActualOrdinaryHeldPhysicalCoordinates N I RR)
    (V : Config M.val) (g : Site M.val → SU2)
    (χ : ℝ → ℝ) (rout : ℝ)
    (active : Link N.val → Bool)
    (coarseArgs : List (Link M.val)) (fineArgs : List (Link N.val))
    (z : A.used → ℝ) : ℝ :=
  ((coarseArgs.map fun e =>
    smallProfile χ rout (actualCorrectedAxialRadiusJan02 V g e)).prod) *
  ((fineArgs.map fun e =>
    smallProfile χ rout (if active e then actualOldOneUsedLinkRadius432 A z e else 0)).prod)

/-- Erase the COLOR only from the *physical row identifier* before
choosing a common protected profile. The argument/read closure is
the union across all three original colors, not the first color's
closure. This helper does not change numerical selected keys. -/
def actualCorrectedMeanColorReadUnionJan02
    (read : Fin 3 → ActualOldCurrentReadPacket432 N.val M.val I) :
    ActualOldCurrentReadPacket432 N.val M.val I :=
  (List.ofFn read).foldl actualOldCurrentReadPacketUnion432 {}

/-- Concrete shared width on a short lifted axial rectangle of
half-width H. The strict chart delay must check this chosen width
against the genuine original compatibility cutoff before selection. -/
def actualCorrectedCurrentOuterWidthJan02
    (H : ℕ) (cchart t tc : ℝ) : ℝ :=
  2 * cchart * t + 128 * Real.pi * (H + 1 : ℝ)^2 * max t tc

end Step17Source.Occupied.Marked
