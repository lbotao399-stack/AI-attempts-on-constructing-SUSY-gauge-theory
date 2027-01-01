import AxialCurrent.Data
import TraceSpin.Witness
import ChargeSquare.Rotation

/-! Reprove the algebra at the one real parameter carried by the dotted equation. This uses the argument of TraceSpin.Witness and TraceSpin.Algebra with only that equation. The only comparison at short distance here is the rotation representation. -/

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
namespace AxialCurrent

variable {P : Programme} {E : Euclid P} {n : Names}

def DottedLaw (T : Theory) (a : ℝ) : Prop :=
  ∀ α' μ α, T.δb α' (T.J μ α) = (a : ℂ) • ∑ ν, tm ν α α' •
    (T.Θ μ ν + (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν)

theorem at_dotted (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (words : SeparatedWords P E) (ward : EuclideanWard P) (stress : StressWard P)
    (cs : CurrentSpin P) (sp : ChargeSpin P) (s : Selection P.R) (e : EnergyZero (P.limit s).T)
    {a : ℝ} (h : DottedLaw (P.limit s).T a) :
    let T := (P.limit s).T
    ChargeSquare.MixedAt (withNumbers T a 0 0) ∧
      (∀ i μ V, T.δ i (T.der μ V) = T.der μ (T.δ i V)) ∧
      (∀ i μ V, T.δb i (T.der μ V) = T.der μ (T.δb i V)) ∧
      ∀ μ ν V, T.der μ (T.der ν V) = T.der ν (T.der μ V) := by
  obtain ⟨q,j,ω,hq,hj,hw,L⟩ := exists_local l c ch words s
  have onto := (built l c ch s).onto
  have w := ward s onto e q j ω hq hj hw
  have z := stress s onto e q j ω hq hj hw
  let U := withNumbers (P.limit s).T a 0 0
  have m : WardLabels.Local U ω := ⟨{ L.rules with }, L.sep, L.single, L.rotate⟩
  exact ⟨WardLabels.mixed m w z ⟨(cs s e).J,(cs s e).Jb⟩ ⟨(sp s e).spin,(sp s e).spinb⟩ h,
    fun i => var_der L (w i).1, fun i => var_der L (w i).2, der_der L⟩

theorem before_first (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (words : SeparatedWords P E) (odd : Energy.OddCurrents P) (cons : CurrentConserved P)
    (ward : EuclideanWard P) (real : ChargeWitness.WardAtRealTime) (mir : MirrorNames P)
    (closed : ChargesFromLabels) (tc : TotalFromCharge) (sup : ∀ t, (∃ Q Qb, ChargeActionT (withQ (P.limit t).T Q Qb)) → ChargeActionT (P.limit t).T)
    (named : Named P n) (dims : NameDims n) (stress : StressWard P)
    (cs : CurrentSpin P) (sp : ChargeSpin P) (s : Selection P.R) (e : EnergyZero (P.limit s).T)
    (fr : ChargeSquare.RotationData (P.limit s).T)
    {a : ℝ} (h : DottedLaw (P.limit s).T a) :
    let U := withNumbers (P.limit s).T a 0 0
    ChargeActionT U ∧ LabelAlgebraT U ∧ (U.Q 0 ^ 2 = 0) ∧
      ∀ i μ V, U.δ i (U.der μ V) = U.der μ (U.δ i V) := by
  have B := built l c ch s
  have sv := starVariation l c ch words odd cons ward real (currentStar_of_mirror mir) s e
  have ss (V) : (P.limit s).T.star ((P.limit s).T.star V) = V := by
    obtain ⟨V,rfl⟩ := B.onto V
    rw [B.star,B.star]
    exact (null_iff B _ _).1 ((l.refl s).star_star V)
  obtain ⟨mx,der,db,dd⟩ := at_dotted l c ch words ward stress cs sp s e h
  have ca := implement_at l c ch words odd cons ward real (currentStar_of_mirror mir) closed tc sup sp s e mx
  have d := (dims_of_names B (named s) dims).2.2
  let U := withNumbers (P.limit s).T a 0 0
  have u : ChargeActionT U := ⟨ca.star,ca.vacuum,ca.variation⟩
  have mm := ChargeSquare.torus_part fr
  have z := ChargeSquare.operator_square (T := U) { B.fields with }
    ⟨B.spaces.dim_mono,B.spaces.dim_finite,B.spaces.dim_top,B.spaces.der_dim,B.spaces.star_dim⟩
    ⟨B.rotations.rot_dim,B.rotations.rot_poly⟩ mm
    ⟨(sp s e).spin,(sp s e).spinb⟩ u (fun k V hk => (d 0 k V hk).1) (mx 0 0) (der 0)
  have sq := ChargeSquare.label_square (mixtureInjective_of_leaves l c ch s) (sp s e) ca z
  have un := MassScalar.polarize (sp s e) sq
  have bn := MassScalar.barred (sp s e) sv ss un
  exact ⟨u,⟨un,bn,mx,dd,db⟩,z,der⟩

end AxialCurrent

#print axioms AxialCurrent.at_dotted
#print axioms AxialCurrent.before_first
