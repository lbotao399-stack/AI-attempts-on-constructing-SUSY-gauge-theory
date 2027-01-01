import ChiralAlignment.Device

/-! A fixed probe with a positive floor is equivalent to asymptotic tests on possibly different probes. The proof requires the rotation comparison but none of the remaining clauses of the short-distance frame. -/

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
namespace ChiralAlignment

variable {P : Programme} {E : Euclid P} {n : Names}

theorem criterion (l : LatticeFacts P E) (ch : Chosen P E) (named : Named P n)
    (k : LatticeDag.Xi.PlusName n) (dims : NameDims n) (mir : MirrorNames P)
    (words : SeparatedWords P E) (ward : EuclideanWard P)
    (rot : LatticeRotations E) (curr : QuarterCurrent n)
    (low : ∀ s, EnergyZero (P.limit s).T → LowJ (P.limit s).T)
    (o : ChargeSquare.RotationComparison P) (s : Selection P.R) (e : EnergyZero (P.limit s).T) :
    Calibrated n s ↔ (∀ i, (P.limit s).T.δb i (P.limit s).T.φ = 0) ∧
      (P.limit s).T.δb 1 (P.limit s).T.φb ≠ 0 := by
  obtain ⟨ω,D⟩ := device l ch named words ward s e
  refine ⟨fun h => ?_,fun t => calibrate (fixed_reading D (t.1 1) t.2)⟩
  have c := Recon.closedLeaves
  have B := built l c ch
  have r := o s e (B s).rotations
  have spin := ChargeSquare.spin_from_rotations rot B named curr low o
  have cs := ChargeSquare.current_spin l c ch mir spin
  have sp := chargeSpin_of_ward l c ch words ward cs
  have sc := positive_scalar rot s (B s) named k dims.φ r
  have sb := reflected_scalar l c ch mir s e sc
  obtain ⟨⟨p,m⟩,_,d⟩ := dims_of_names (B s) (named s) dims
  exact line r (sp s e) sc sb (d 1 6 _ p).2 (d 1 6 _ m).2 (no_slope D h)

theorem fixed_iff (l : LatticeFacts P E) (ch : Chosen P E) (named : Named P n)
    (k : LatticeDag.Xi.PlusName n) (dims : NameDims n) (mir : MirrorNames P)
    (words : SeparatedWords P E) (ward : EuclideanWard P)
    (rot : LatticeRotations E) (curr : QuarterCurrent n)
    (low : ∀ s, EnergyZero (P.limit s).T → LowJ (P.limit s).T)
    (o : ChargeSquare.RotationComparison P) (s : Selection P.R) (e : EnergyZero (P.limit s).T) :
    One n s ↔ Calibrated n s := by
  obtain ⟨ω,D⟩ := device l ch named words ward s e
  refine ⟨calibrate,fun h => ?_⟩
  have t := (criterion l ch named k dims mir words ward rot curr low o s e).mp h
  exact fixed_reading D (t.1 1) t.2

/-- In particular the original A flux then vanishes on every fixed probe. -/
theorem every_probe (l : LatticeFacts P E) (ch : Chosen P E) (named : Named P n)
    (k : LatticeDag.Xi.PlusName n) (dims : NameDims n) (mir : MirrorNames P)
    (words : SeparatedWords P E) (ward : EuclideanWard P)
    (rot : LatticeRotations E) (curr : QuarterCurrent n)
    (low : ∀ s, EnergyZero (P.limit s).T → LowJ (P.limit s).T)
    (o : ChargeSquare.RotationComparison P) (s : Selection P.R) (e : EnergyZero (P.limit s).T)
    (h : Calibrated n s) :
    (∀ w : Probe, Tiny (w.flux n s n.φ)) ∧ One n s := by
  obtain ⟨ω,D⟩ := device l ch named words ward s e
  have t := (criterion l ch named k dims mir words ward rot curr low o s e).mp h
  refine ⟨fun w => ?_,fixed_reading D (t.1 1) t.2⟩
  simpa only [t.1 1,w.at_zero D.loc,sub_zero] using D.pos w

end ChiralAlignment

#print axioms ChiralAlignment.criterion
#print axioms ChiralAlignment.fixed_iff
#print axioms ChiralAlignment.every_probe
