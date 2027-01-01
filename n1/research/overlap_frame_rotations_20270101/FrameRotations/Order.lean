import FrameRotations.Stage
import ChiralAlignment.Forward

/-! The Ward proof of spin and the operator and label square precede the measurements of the charges, sizes and shell. -/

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

theorem prior (l : LatticeFacts P E) (ch : Chosen P E) (named : Named P n)
    (dims : NameDims n) (mir : MirrorNames P)
    (sup : ∀ t, (∃ Q Qb, ChargeActionT (withQ (P.limit t).T Q Qb)) → ChargeActionT (P.limit t).T)
    (w : FixedWords.Readings P E) (rot : LatticeRotations E) (curr : QuarterCurrent n)
    (stress : StressWard P) (tests : Euclidean P)
    (law : ChiralAlignment.Input P n) (s : Selection P.R) (e : EnergyZero (P.limit s).T) :
    Available (P.limit s).T := by
  have low (t) (z) := (law t z).1
  have B := built l Recon.closedLeaves ch
  have spin := ChargeSquare.spin_from_rotations rot B named curr low (before_square tests)
  have cs := ChargeSquare.current_spin l Recon.closedLeaves ch mir spin
  have sp := chargeSpin_of_ward l Recon.closedLeaves ch w.words w.ward cs
  obtain ⟨a,h⟩ := (law s e).2.2
  exact ⟨sp s e,a,h,square l ch named dims mir sup w rot curr stress tests low s e h⟩

theorem from_stage (l : LatticeFacts P E) (ch : Chosen P E) (named : Named P n)
    (dims : NameDims n) (mir : MirrorNames P)
    (sup : ∀ t, (∃ Q Qb, ChargeActionT (withQ (P.limit t).T Q Qb)) → ChargeActionT (P.limit t).T)
    (w : FixedWords.Readings P E) (rot : LatticeRotations E) (curr : QuarterCurrent n)
    (stress : StressWard P) (f : Staged P)
    (law : ChiralAlignment.Input P n) : ShortDistanceFrame freeM P :=
  restore_frame f (prior l ch named dims mir sup w rot curr stress f.1 law)

end FrameRotations

#print axioms FrameRotations.prior
#print axioms FrameRotations.from_stage
