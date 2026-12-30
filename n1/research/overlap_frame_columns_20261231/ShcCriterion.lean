import ShcOriginal
import UsFrame
import GthFull

/-!
# A coordinate description of the whole short-distance-frame input
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

open LatticeDag.RingSplit.FreeModel

variable {T : Theory} {F : Frame freeM T} {N : ℕ} {σ : ℕ → ℕ}

def MatrixFrame (P : Programme) : Prop :=
  ∀ s : Selection P.R, EnergyZero (P.limit s).T → ∀ h : LabelRotations (P.limit s).T,
    ∃ A : Frame freeM (P.limit s).T,
      (∀ N, SampleTest h A N) ∧ ChargeColumns A ∧ Growth A ∧ ShellEntries A

theorem matrix_frame (P : Programme) : MatrixFrame P ↔ ShortDistanceFrame freeM P := by
  rw [← frame_test]
  simp only [MatrixFrame,FiniteFrame,growth_iff,shell_iff]

#print axioms FrameRotation.MatrixFrame
#print axioms FrameRotation.matrix_frame
end FrameRotation
