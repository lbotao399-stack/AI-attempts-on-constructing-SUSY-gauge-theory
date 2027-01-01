import MassScalar.Reflected

/-! Fix the theory's current coefficients before using the axial transformation law. Compare Action.multiplet_of_half. -/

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
namespace MassScalar

variable {T : Theory} {P : Programme} {E : Euclid P} {n : Names}

theorem supplied_variations (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) (words : SeparatedWords P E)
    (odd : Energy.OddCurrents P) (cons : CurrentConserved P) (ward : EuclideanWard P) (real : ChargeWitness.WardAtRealTime)
    {n : Names} (named : Named P n) (dims : NameDims n) (half : LocalMultiplet P) (mirror : MirrorNames P) (supplied : Supplied P)
    (pa : OneMap.ParityOfLabels P) : CurrentVariations P := by
  intro s e
  have B := built l c chosen s
  have inj := mixtureInjective_of_leaves l c chosen s
  have m := mirror s e
  have sv := starVariation l c chosen words odd cons ward real (currentStar_of_mirror mirror) s e
  obtain ⟨a, r, h⟩ := half s e
  have sp := star_par_of_built (l.rot s) B
  have ss (V) : (P.limit s).T.star ((P.limit s).T.star V) = V := by
    obtain ⟨V, rfl⟩ := B.onto V
    rw [B.star, B.star]; exact (null_iff B _ _).1 ((l.refl s).star_star V)
  have ps (V) : (P.limit s).T.par ((P.limit s).T.star V) = (P.limit s).T.star ((P.limit s).T.par V) := by
    rw [← sp V, Xi.par_par]
  have d := dims_of_names B (named s) dims
  have pR := fun μ => level_even (E := E) pa s B (d.2.1 μ)
  have pφb := level_even (E := E) pa s B d.1.2
  obtain ⟨rb, v⟩ := variations (T := withNumbers (P.limit s).T a r 0) { B.fields with } inj
    ⟨m.φ, m.R, m.J, m.Θ⟩ h ss pR pφb (fun μ α => ((odd s).1 μ α).1) ps sv
  exact supplied.numbers s ⟨a, r, rb, v⟩

end MassScalar

#print axioms MassScalar.supplied_variations
