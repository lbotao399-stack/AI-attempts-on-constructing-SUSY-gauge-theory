import AftShell

/-!
# Finite tests and the native short-distance frame
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

open LatticeDag.RingSplit.FreeModel

def CompactTest {T : Theory} (h : LabelRotations T) (F : Frame freeM T) (N : ℕ) : Prop :=
  ∃ s : Finset CompactPair, Covers h N s ∧ s.card ≤ 2 * (freeM.d N)^2 ∧
    ∀ k ∈ s, RotColumns h F N k.val

def FixedFrame (P : Programme) : Prop :=
  ∀ s : Selection P.R, EnergyZero (P.limit s).T → ∀ h : LabelRotations (P.limit s).T,
    ∃ F : Frame freeM (P.limit s).T,
      (∀ N, CompactTest h F N) ∧ ChargeColumns F ∧ Growth F ∧ ShellEntries F

def IntertwinerClaim : Prop :=
  ∀ {T : Theory} {M : LatticeDag.RingSplit.Free} {F : Frame M T},
    LabelRotations T → RotLimit F → Equivalent M T

def CompactClaim : Prop :=
  ∀ {T : Theory} (h : LabelRotations T) (N : ℕ) (_ : Nonempty (T.dim N ≃ₗ[ℂ] freeM.X N)),
    ∃ s : Finset CompactPair, Covers h N s ∧ s.card ≤ 2 * (freeM.d N)^2 ∧
      ∀ F : Frame freeM T, (∀ g, RotColumns h F N g) ↔ ∀ k ∈ s, RotColumns h F N k.val

def ChargeClaim : Prop :=
  ∀ {T : Theory} {F : Frame freeM T}, ChargeColumns F →
    (∀ᶠ i in atTop, F.c i ≠ 0) ∧ ∀ N α (x : T.dim N), T.δb α x.val ∈ T.dim (N+1)

def GrowthClaim : Prop := ∀ {T : Theory} (F : Frame freeM T), Growth F ↔ F.Sizes

def ShellClaim : Prop := ∀ {T : Theory} (F : Frame freeM T), ShellEntries F ↔ F.Shell

def FrameClaim : Prop := ∀ P, FixedFrame P ↔ ShortDistanceFrame freeM P

#print axioms FrameRotation.CompactTest
#print axioms FrameRotation.FixedFrame
#print axioms FrameRotation.IntertwinerClaim
#print axioms FrameRotation.CompactClaim
#print axioms FrameRotation.ChargeClaim
#print axioms FrameRotation.GrowthClaim
#print axioms FrameRotation.ShellClaim
#print axioms FrameRotation.FrameClaim
end FrameRotation
