import FrameRotations.Single
import FrameRotations.Square
import FrameRotations.Criterion

/-! Separate the early comparison from the remaining measurements. A later choice of coordinates must work simultaneously for all later tests. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
open LatticeDag.Xi LatticeDag.Decay
open TraceSpin
open LatticeDag.Construct LatticeOpen
open AxialCurrent
namespace FrameRotations

variable {P : Programme} {E : Euclid P} {n : Names}

/-- All data in this predicate are derived before the single-component test. -/
def Available (T : Theory) : Prop :=
  ChargeSpinT T ∧ ∃ a : ℝ, DottedLaw T a ∧
    let U := withNumbers T a 0 0
    ChargeActionT U ∧ LabelAlgebraT U ∧ U.Q 0 ^ 2 = 0 ∧
      ∀ i μ V, U.δ i (U.der μ V) = U.der μ (U.δ i V)

def Later (T : Theory) : Prop :=
  ∀ l : LabelRotations T, ∃ C : Coordinates T, Rotations l (measured C) ∧
    Component C 1 ∧ (measured C).Sizes ∧ (measured C).Shell

def Staged (P : Programme) : Prop :=
  Euclidean P ∧ ∀ s : Selection P.R, EnergyZero (P.limit s).T →
    Available (P.limit s).T → Later (P.limit s).T

theorem staged (f : ShortDistanceFrame freeM P) : Staged P := by
  refine ⟨(euclidean_iff P).mpr (ChargeSquare.rotation_part f),?_⟩
  intro s e _ l
  obtain ⟨C,r,w,z,b⟩ := (tested_iff P).mpr f s e l
  exact ⟨C,r,w 1,z,b⟩

theorem restore_frame (h : Staged P)
    (p : ∀ s : Selection P.R, EnergyZero (P.limit s).T → Available (P.limit s).T) :
    ShortDistanceFrame freeM P := by
  intro s e l
  obtain ⟨C,r,w,z,b⟩ := h.2 s e (p s e) l
  exact ⟨measured C,(single (p s e).1 r w).free r,z,b⟩

end FrameRotations

#print axioms FrameRotations.staged
#print axioms FrameRotations.restore_frame
