import FrameRotations.Before
import AxialCurrent.Early

/-! Apply the two rotation tests before invoking convergence of the dotted charges. No shell or size inequality enters the square. -/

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

/-- Produce the operator square, both label squares and the mixed identity.
The dotted equation is only needed at the selection in question. -/
theorem square (l : LatticeFacts P E) (ch : Chosen P E) (named : Named P n)
    (dims : NameDims n) (mir : MirrorNames P)
    (sup : ∀ t, (∃ Q Qb, ChargeActionT (withQ (P.limit t).T Q Qb)) → ChargeActionT (P.limit t).T)
    (w : FixedWords.Readings P E) (rot : LatticeRotations E) (curr : QuarterCurrent n)
    (stress : StressWard P) (tests : Euclidean P)
    (low : ∀ s, EnergyZero (P.limit s).T → LowJ (P.limit s).T)
    (s : Selection P.R) (e : EnergyZero (P.limit s).T)
    {a : ℝ} (h : DottedLaw (P.limit s).T a) :
    let U := withNumbers (P.limit s).T a 0 0
    ChargeActionT U ∧ LabelAlgebraT U ∧ U.Q 0 ^ 2 = 0 ∧
      ∀ i μ V, U.δ i (U.der μ V) = U.der μ (U.δ i V) := by
  exact AxialCurrent.early l ch named dims mir sup w rot curr stress (before_square tests)
    low s e h

end FrameRotations

#print axioms FrameRotations.square
