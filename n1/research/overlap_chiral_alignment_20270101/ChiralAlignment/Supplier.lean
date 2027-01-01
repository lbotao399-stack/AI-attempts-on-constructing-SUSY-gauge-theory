import ChiralAlignment.Comparison
import ChiralAlignment.Forward

/-! From the same raw coefficients at all cutoffs to the calibrated input. For the original current the level bound is automatic. The comparison of the transported columns and the dotted variation remain explicit. -/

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
  {X : LatticeGap.Xi.Auxiliary P} {D : BoundsSplit.Notes P.tr}

theorem calibrate_of_orientation (l : LatticeFacts P E) (ch : Chosen P E) (named : Named P n)
    (li : ListConditions n) (mir : MirrorNames P)
    (w : FixedWords.Readings P E) (rot : LatticeRotations E) (curr : QuarterCurrent n)
    (low : ∀ s, EnergyZero (P.limit s).T → LowJ (P.limit s).T)
    (o : Orientation P) (s : Selection P.R) (e : EnergyZero (P.limit s).T) :
    One n s := by
  have z := identify l ch named li.name li.dims mir w.words w.ward rot curr low o s e
  obtain ⟨_,u⟩ := device l ch named w.words w.ward s e
  exact fixed_reading u (z.1 1) z.2.1

theorem from_source (r : OneMap.Renorm X D) (li : ListConditions n) (z : P.tr.Massless)
    {x y : ℂ} (j : n.J = LatticeSymm.current x y)
    (l : LatticeFacts P E) (ch : Chosen P E) (named : Named P n) (mir : MirrorNames P)
    (w : FixedWords.Readings P E) (rot : LatticeRotations E) :
    ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ Bare P.R X n c d ∧
      ∀ (u : ChargedWave.Chart) (b : ℕ → ℝ) (C : ℝ),
        Tendsto u.tier atTop atTop → Summable b → Registered X n c d u b C →
        (∀ s, EnergyZero (P.limit s).T → ∃ a : ℝ, DottedLaw (P.limit s).T a) →
        Input P n := by
  obtain ⟨c,d,p,q,b,h⟩ := at_zero r li z
  refine ⟨c,d,p,q,b,?_⟩
  intro u a C up sm rg law
  have dm : ∀ μ i, n.J μ i ∈ Label.dim 7 := by rw [j]; exact LatticeSymm.current_dim x y
  have low (s) (_ : EnergyZero (P.limit s).T) :=
    low_of_names l Recon.closedLeaves ch named dm s
  intro s e
  have test := calibrate_of_orientation l ch named li mir w rot (LatticeSymm.current_law j)
    low (h u a C up sm rg) s e
  exact ⟨low s e,calibrate test,law s e⟩

end ChiralAlignment

#print axioms ChiralAlignment.calibrate_of_orientation
#print axioms ChiralAlignment.from_source
