import UsRebuild

/-!
# Compact column tests are equivalent to the original short-distance frame
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

open LatticeDag.RingSplit.FreeModel
variable {T : Theory} {h : LabelRotations T} {N : ℕ} {F : Frame freeM T}

def FiniteFrame (P : Programme) : Prop :=
  ∀ s : Selection P.R, EnergyZero (P.limit s).T → ∀ h : LabelRotations (P.limit s).T,
    ∃ E : Frame freeM (P.limit s).T,
      (∀ N, SampleTest h E N) ∧ ChargeColumns E ∧ E.Sizes ∧ E.Shell

theorem frame_test (P : Programme) : FiniteFrame P ↔ ShortDistanceFrame freeM P := by
  constructor
  · intro f s z r
    obtain ⟨E,a,b,c,d⟩ := f s z r
    exact full_of_columns r Recon.freeFacts (fun N => recover_sample (a N)) b c d
  · intro f s z r
    obtain ⟨E,a,b,c⟩ := f s z r
    obtain ⟨e,g⟩ := columns_of_native r a
    exact ⟨E,fun N k _ => e N k.val,g,b,c⟩

theorem sample_cost (h : LabelRotations T) (F : Frame freeM T) (N : ℕ) :
    (@sample T h N (Module.Finite.equiv (F.J N 0).symm)).card ≤ 2 * (freeM.d N)^2 := by
  letI : FiniteDimensional ℂ (T.dim N) := Module.Finite.equiv (F.J N 0).symm
  exact sample_bound h N (F.J N 0)

#print axioms FrameRotation.FiniteFrame
#print axioms FrameRotation.frame_test
#print axioms FrameRotation.sample_cost
end FrameRotation
