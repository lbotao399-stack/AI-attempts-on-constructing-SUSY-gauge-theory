import ChiralAlignment.Equivalence
import AxialCurrent.Data
import AxialCurrent.Columns

/-! Physical readings are sufficient before selecting the numerical parameters of the full multiplet. The original real coefficient is preserved. -/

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
open AxialCurrent
open LatticeDag.Construct LatticeOpen
namespace ChiralAlignment

variable {P : Programme} {E : Euclid P} {n : Names}

def MeasuredAt (n : Names) (s : Selection P.R) : Prop :=
  Calibrated n s ∧ ∃ a : ℝ, DottedLaw (P.limit s).T a

def Input (P : Programme) (n : Names) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → LowJ (P.limit s).T ∧ MeasuredAt n s

theorem clover {x y : ℂ} (j : n.J = LatticeSymm.current x y)
    (l : LatticeFacts P E) (ch : Chosen P E) (named : Named P n)
    (h : ∀ s, EnergyZero (P.limit s).T → MeasuredAt n s) :
    QuarterCurrent n ∧ Input P n := by
  have d : ∀ μ i, n.J μ i ∈ Label.dim 7 := by rw [j]; exact LatticeSymm.current_dim x y
  exact ⟨LatticeSymm.current_law j,fun s e => ⟨low_of_names l Recon.closedLeaves ch named d s,h s e⟩⟩

theorem supply (l : LatticeFacts P E) (ch : Chosen P E) (named : Named P n)
    (li : ListConditions n) (mir : MirrorNames P)
    (w : FixedWords.Readings P E) (rot : LatticeRotations E) (curr : QuarterCurrent n)
    (r : ChargeSquare.RotationComparison P) (h : Input P n) : TwoMultiplet P := by
  have low (s) (e) := (h s e).1
  intro s e
  obtain ⟨m,c,a,v⟩ := h s e
  have z := (criterion l ch named li.name li.dims mir w.words w.ward rot curr low r s e).mp c
  exact ⟨m,a,z.1,v⟩

end ChiralAlignment

#print axioms ChiralAlignment.clover
#print axioms ChiralAlignment.supply
