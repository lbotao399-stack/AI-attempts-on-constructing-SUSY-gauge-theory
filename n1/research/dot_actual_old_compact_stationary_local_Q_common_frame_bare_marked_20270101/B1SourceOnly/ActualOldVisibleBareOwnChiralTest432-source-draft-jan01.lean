import ActualOldVisibleBareOrderedStencilCharge432
import ActualOldNativeSelectedAssignmentCharge432
import OriginalActualThreeListArgumentMatrices948

/-! Literal own-chiral bare spinor test coefficients from original Words (1)
X=P_+ J a†+P_- a. The actual signed source has creation and removal
coordinates, not an arbitrary phase of a full uncentered raw column.
Both spin and color of the actual finite lattice slot are retained.
A physical test must register this exact unprojected read; projected Pi
and full raw-contact conversions are separate. -/
noncomputable section
open scoped BigOperators Matrix
open ReadingFit
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualThreeListArgumentMatrices948
open OrderedIndex
namespace ActualOldVisiblePhysical432

variable {N : ℕ} [NeZero N]
local notation "S" => Slot N
local notation "O" => SignedSlot S

def actualBareRawSpinRead432 (Pplus J Pminus : Matrix S S ℂ)
    (i : S) (o : O) : ℂ :=
  match o with
  | .inl j => rawCreation Pplus J j i
  | .inr j => rawRemoval Pminus i j

theorem actualBareRawSpinRead_wrong432
    (Pplus J Pminus : Matrix S S ℂ)
    (hplus : ∀ i j, ¬ i.2.1.val < 2 → Pplus i j = 0)
    (hminus : ∀ i j, i.2.1.val < 2 → Pminus i j = 0)
    (i : S) (o : O)
    (h : actualOldSignedCharge432 o ≠ actualOldNativeRawCharge432 i) :
    actualBareRawSpinRead432 Pplus J Pminus i o = 0 := by
  cases o with
  | inl j =>
      have hn : ¬ i.2.1.val < 2 := by
        intro hs
        exact h (by simp [actualOldSignedCharge432,actualOldNativeRawCharge432,hs])
      simp only [actualBareRawSpinRead432,rawCreation,Matrix.transpose_apply,Matrix.mul_apply]
      exact Finset.sum_eq_zero (fun k _ => by rw [hplus i k hn,zero_mul])
  | inr j =>
      have hp : i.2.1.val < 2 := by
        by_contra hn
        exact h (by simp [actualOldSignedCharge432,actualOldNativeRawCharge432,hn])
      exact hminus i j hp

/-- Each bare test atom has its literal unprojected site-polynomial
and fixed physical spin/color. Profile and curvature differentiations
only change its scalar coefficient and/or physical gauge read, not its
spin. The actual original coefficient phi and same physical chart are
inputs. This sum precedes every projected tensor reading. -/
def actualBareAtomRead432 (Pplus J Pminus : Matrix S S ℂ)
    (phi : ReadingFit.Atom → S → ℂ) (p : ReadingFit.Atom) (o : O) : ℂ :=
  ∑ i, phi p i * actualBareRawSpinRead432 Pplus J Pminus i o

theorem actualBareAtomRead_wrong432
    (Pplus J Pminus : Matrix S S ℂ)
    (hplus : ∀ i j, ¬ i.2.1.val < 2 → Pplus i j = 0)
    (hminus : ∀ i j, i.2.1.val < 2 → Pminus i j = 0)
    (phi : ReadingFit.Atom → S → ℂ)
    (hPhi : ∀ p i, phi p i ≠ 0 → i.2.1 = p.2.1)
    (p : ReadingFit.Atom) (o : O)
    (h : actualOldSignedCharge432 o ≠ actualReadingFitAtomCharge432 p) :
    actualBareAtomRead432 Pplus J Pminus phi p o = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases he : phi p i = 0
  · simp [he]
  · have hi : actualOldNativeRawCharge432 i = actualReadingFitAtomCharge432 p := by
      simp [actualOldNativeRawCharge432,actualReadingFitAtomCharge432,hPhi p i he]
    rw [actualBareRawSpinRead_wrong432 Pplus J Pminus hplus hminus i o (by rwa [hi]),mul_zero]

end ActualOldVisiblePhysical432
