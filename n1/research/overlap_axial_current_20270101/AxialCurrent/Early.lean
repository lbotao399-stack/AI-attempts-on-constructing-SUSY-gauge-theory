import AxialCurrent.Before
import FixedWords.Ward
import TraceSpin.Support
import MassScalar.Restore

/-! The charge square before the short-distance variation and shell estimates, including a direct entry for the preceding three-equation list. -/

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
namespace AxialCurrent

variable {P : Programme} {E : Euclid P} {n : Names}

/-- Produce the operator square, both label squares and the mixed identity.
The dotted equation is only needed at the selection in question. -/
theorem early (l : LatticeFacts P E) (ch : Chosen P E) (named : Named P n)
    (dims : NameDims n) (mir : MirrorNames P)
    (sup : ∀ t, (∃ Q Qb, ChargeActionT (withQ (P.limit t).T Q Qb)) → ChargeActionT (P.limit t).T)
    (w : FixedWords.Readings P E) (rot : LatticeRotations E) (curr : QuarterCurrent n)
    (stress : StressWard P) (rotations : ChargeSquare.RotationComparison P)
    (low : ∀ s, EnergyZero (P.limit s).T → LowJ (P.limit s).T)
    (s : Selection P.R) (e : EnergyZero (P.limit s).T)
    {a : ℝ} (h : DottedLaw (P.limit s).T a) :
    let U := withNumbers (P.limit s).T a 0 0
    ChargeActionT U ∧ LabelAlgebraT U ∧ U.Q 0 ^ 2 = 0 ∧
      ∀ i μ V, U.δ i (U.der μ V) = U.der μ (U.δ i V) := by
  have c := Recon.closedLeaves
  have B := built l c ch
  have spin := ChargeSquare.spin_from_rotations rot B named curr low rotations
  have cs := ChargeSquare.current_spin l c ch mir spin
  have sp := chargeSpin_of_ward l c ch w.words w.ward cs
  have cons := currentConserved_of_ward l c ch w.words w.ward stress
  exact before_first l c ch w.words w.odd cons w.ward WardReal.wardAtRealTime mir
    Recon.chargesFromLabels Recon.totalFromCharge sup named dims stress cs sp s e (rotations s e (B s).rotations) h

/-- Direct use at the preceding three-equation interface. This precedes the
convergence of variations, the size and shell hypotheses and both restorations. -/
theorem square_of_three (l : LatticeFacts P E) (ch : Chosen P E) (named : Named P n)
    (dims : NameDims n) (mir : MirrorNames P)
    (sup : ∀ t, (∃ Q Qb, ChargeActionT (withQ (P.limit t).T Q Qb)) → ChargeActionT (P.limit t).T)
    (w : FixedWords.Readings P E) (rot : LatticeRotations E) (curr : QuarterCurrent n)
    (stress : StressWard P) (rotations : ChargeSquare.RotationComparison P)
    (three : ThreeMultiplet P) (s : Selection P.R) (e : EnergyZero (P.limit s).T) :
    (P.limit s).T.Q 0 ^ 2 = 0 := by
  have low (t) (z : EnergyZero (P.limit t).T) : LowJ (P.limit t).T := by
    obtain ⟨a,r,x⟩ := three t z
    obtain ⟨u,v,d⟩ := dims_of_names (built l Recon.closedLeaves ch t) (named t) dims
    exact degree x u.2 v d
  obtain ⟨a,r,x⟩ := three s e
  exact (early l ch named dims mir sup w rot curr stress rotations low s e (a := a) x.δbJ).2.2.1

end AxialCurrent

#print axioms AxialCurrent.early
#print axioms AxialCurrent.square_of_three
