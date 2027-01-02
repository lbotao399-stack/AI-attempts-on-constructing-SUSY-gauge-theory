import B7ActualOldAnalyticPairedRawEnergy432
import ActualOldReverseHeldWeightedAffineOwnerValues432
import ActualCorrectedCurrentProfilesJan02

/-! The existing raw short source already uses the unmasked
actualOldAnalyticRawValue432. This candidate supplies its complementary
unmasked *affine offset* evaluator on the fixed original own windows.
Only the local short coefficient is evaluated this way, not the
physical A, Gaussian law, mandatory owner or original fit. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualSelectedGramWindowBinding851
open scoped Matrix BigOperators

variable {N M : ℕ+} {I : Type} [Fintype I] [DecidableEq I]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val
local notation "RR" => ActualOldAllChannelInputRow432 N M
local notation "Col" => Link N.val × Fin 3
variable (A : ActualOrdinaryHeldPhysicalCoordinates N I RR)

/-- Dcopy is the literal original copied-field Input eval with
Qbar from the SAME fixed chosen reference table. Not the moving
raw min-Q. Local rows are the original complete touching roster
of the short numerical source. Off-roster f is retained. -/
def actualCorrectedShortAffineRowsJan02
    (Dcopy : H → ActualSixPhysicalRows851.Rows F B C K)
    (selected : H → InputRow F B → Bool)
    (localRows : Finset RR) : XuGap.Sprint19.Rows Col RR :=
  { A.rows with f := fun a =>
      if a ∈ localRows ∧ selected a.1 a.2 = true then
        A.rows.f a + Real.sqrt (1/384 : ℝ) *
          (pull (Dcopy a.1) a.2 - actualOldAnalyticPull432 (Dcopy a.1) a.2)
      else A.rows.f a }

variable (Dcopy : H → ActualSixPhysicalRows851.Rows F B C K)
variable (selected : H → InputRow F B → Bool) (localRows : Finset RR)
local notation "Ran" => actualCorrectedShortAffineRowsJan02 A Dcopy selected localRows

/-- Same w, same used completion, same g. This is a proof-only
short analytic coordinate evaluator with changed f only. It
never creates a separate physical reference Gaussian. -/
def actualCorrectedShortAffineCoordinateJan02
    (z : A.used → ℝ) (q : Col) : ℝ :=
  actualHeldCoordinate A.w Ran (Real.sqrt A.y)⁻¹
    (actualHeldCompletion A.used z A.unused) q

def actualCorrectedShortAffineCurrentJan02
    (z : A.used → ℝ) (h : H) (p : InputRow F B) : ℝ :=
  (∑ q : Col, Ran.L (h,p) q *
    actualCorrectedShortAffineCoordinateJan02 A Dcopy selected localRows z q) +
      Ran.f (h,p)

def actualCorrectedShortAffineMeanJan02
    (h : H) (p : InputRow F B) : ℝ :=
  (∑ q : Col, Ran.L (h,p) q *
    actualHeldCoordinate A.w Ran 0 (fun _ => 0) q) + Ran.f (h,p)

/-- The same original reconstruction with the short local
unmasked coordinate evaluator. UF/frozen are the literal physical
chart inputs, not new data; successful local numerical reads have
no frozen link. Off the local roster this is not a global short
analytic field theorem. -/
def actualCorrectedShortAffineNativeFieldJan02
    (UF : Config N.val) (frozen : Link N.val → Bool)
    (z : A.used → ℝ) : Config N.val :=
  actualHeldNativeField A.w Ran (Real.sqrt A.y)⁻¹ A.Ubar UF frozen
    (actualHeldCompletion A.used z A.unused)

def actualCorrectedShortAffineRadiusJan02
    (z : A.used → ℝ) (e : Link N.val) : ℝ :=
  Real.sqrt (∑ c : Fin 3,
    (actualCorrectedShortAffineCoordinateJan02 A Dcopy selected localRows z (e,c))^2)

/-- Fixed-z short profile uses the SAME analytic a as its raw and
affine source, not the original piecewise physical mean off plateau. -/
def actualCorrectedShortAffineProfileJan02
    (V : Config M.val) (g : Site M.val → SU2)
    (χ : ℝ → ℝ) (rout : ℝ) (active : Link N.val → Bool)
    (coarseArgs : List (Link M.val)) (fineArgs : List (Link N.val))
    (z : A.used → ℝ) : ℝ :=
  ((coarseArgs.map fun e =>
    smallProfile χ rout (actualCorrectedAxialRadiusJan02 V g e)).prod) *
  ((fineArgs.map fun e =>
    smallProfile χ rout (if active e then
      actualCorrectedShortAffineRadiusJan02 A Dcopy selected localRows z e else 0)).prod)

/-- Gram is literally unchanged: only the source f is modified.
Native principal-window solver and covariance use the same L. -/
theorem actualCorrectedShortAffineGramJan02 :
    fullSelectedGram A.w Ran = fullSelectedGram A.w A.rows := by
  rfl

/-- If every actual local selected copied pull equals its
unmasked value, then the entire row update is identity.
Outside the true local roster it was never changed. -/
theorem actualCorrectedShortAffineIntactJan02
    (hp : ∀ a ∈ localRows, selected a.1 a.2 = true →
      pull (Dcopy a.1) a.2 = actualOldAnalyticPull432 (Dcopy a.1) a.2) :
    Ran = A.rows := by
  unfold actualCorrectedShortAffineRowsJan02
  congr 1
  funext a
  split
  · rename_i ha
    rw [hp a ha.1 ha.2, sub_self, mul_zero, add_zero]
  · rfl

end Step17Source.Occupied.Marked
