import TraceSpin.Witness

/-! Get the full label algebra at the original local coefficients. Only the charges part of the supplied choices is used. No application of the current variations record occurs here. -/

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
namespace TraceSpin

variable {P : Programme} {E : Euclid P} {n : Names}

theorem early (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (words : SeparatedWords P E) (odd : Energy.OddCurrents P) (cons : CurrentConserved P)
    (ward : EuclideanWard P) (real : ChargeWitness.WardAtRealTime) (mir : MirrorNames P)
    (closed : ChargesFromLabels) (tc : TotalFromCharge) (sup : ∀ t, (∃ Q Qb, ChargeActionT (withQ (P.limit t).T Q Qb)) → ChargeActionT (P.limit t).T)
    (named : Named P n) (dims : NameDims n) (stress : StressWard P)
    (cs : CurrentSpin P) (sp : ChargeSpin P) (s : Selection P.R) (e : EnergyZero (P.limit s).T)
    {F : Frame freeM (P.limit s).T} (fr : F.Free3)
    {a : ℝ} {r : ℂ} (h : ThreeT (withNumbers (P.limit s).T a r 0)) :
    let U := withNumbers (P.limit s).T a r 0
    ChargeActionT U ∧ LabelAlgebraT U ∧
      ∀ i μ V, U.δ i (U.der μ V) = U.der μ (U.δ i V) := by
  have B := built l c ch s
  have sv := starVariation l c ch words odd cons ward real (currentStar_of_mirror mir) s e
  have ss (V) : (P.limit s).T.star ((P.limit s).T.star V) = V := by
    obtain ⟨V,rfl⟩ := B.onto V
    rw [B.star,B.star]
    exact (null_iff B _ _).1 ((l.refl s).star_star V)
  obtain ⟨mx,der,db,dd⟩ := at_witness l c ch words ward stress cs sp s e h
  have ca := implement_at l c ch words odd cons ward real (currentStar_of_mirror mir) closed tc sup sp s e mx
  have d := (dims_of_names B (named s) dims).2.2
  let U := withNumbers (P.limit s).T a r 0
  have u : ChargeActionT U := ⟨ca.star,ca.vacuum,ca.variation⟩
  have mm := ChargeSquare.frame_matches fr
  have z := ChargeSquare.operator_square (T := U) { B.fields with }
    ⟨B.spaces.dim_mono,B.spaces.dim_finite,B.spaces.dim_top,B.spaces.der_dim,B.spaces.star_dim⟩
    ⟨B.rotations.rot_dim,B.rotations.rot_poly⟩ mm
    ⟨(sp s e).spin,(sp s e).spinb⟩ u (fun k V hk => (d 0 k V hk).1) (mx 0 0) (der 0)
  have sq := ChargeSquare.label_square (mixtureInjective_of_leaves l c ch s) (sp s e) ca z
  have un := MassScalar.polarize (sp s e) sq
  have bn := MassScalar.barred (sp s e) sv ss un
  exact ⟨u,⟨un,bn,mx,dd,db⟩,der⟩

end TraceSpin

#print axioms TraceSpin.early
