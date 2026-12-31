import MassScalar.Numbers
import MassScalar.Polarize
import ChargeSquare.Supply
import ChargeSquare.Rotation

/-! The operator algebra from the reduced current equations. The square vanishes on the entire label space before any action on the components of R is known. -/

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

theorem spin_of_reduced (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (named : Named P n) (dims : NameDims n) (half : LocalMultiplet P)
    (rot : LatticeRotations E) (curr : QuarterCurrent n) (frame : ShortDistanceFrame freeM P) :
    CurrentSpinHalf P := by
  refine currentSpinHalf rot (built l c ch) named curr (fun s e => ?_) frame
  obtain ⟨_,_,h⟩ := half s e
  obtain ⟨u,v,d⟩ := dims_of_names (built l c ch s) (named s) dims
  exact current_dimension h u.2 v d

theorem early_algebra (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (words : SeparatedWords P E) (odd : Energy.OddCurrents P) (ward : EuclideanWard P)
    (real : ChargeWitness.WardAtRealTime) (named : Named P n)
    (closed : ChargesFromLabels) (tc : TotalFromCharge) (dims : NameDims n)
    (mir : Action.MirrorNames P) (sup : Supplied P) (stress : StressWard P)
    (spin : CurrentSpinHalf P) (half : LocalMultiplet P) (pa : OneMap.ParityOfLabels P)
    (act : ChargesAct P) (fr : ShortDistanceFrame freeM P) :
    CurrentVariations P ∧ CurrentSpin P ∧ ChargeSpin P ∧ LabelAlgebra P ∧ P.Supercharges := by
  have cons := currentConserved_of_ward l c ch words ward stress
  have cv := supplied_variations l c ch words odd cons ward real named dims half mir sup pa
  have cs := ChargeSquare.current_spin l c ch mir spin
  have sp := chargeSpin_of_ward l c ch words ward cs
  have tr := ChargeSquare.translations l c ch words ward stress cs sp cv
  have ca : ChargeAction P := fun s e =>
    ChargeSquare.implement l c ch words odd cons ward real (currentStar_of_mirror mir)
      closed tc sup sp s e (tr s e).1
  have la : LabelAlgebra P := by
    intro s e
    have B := built l c ch s
    have ss (V) : (P.limit s).T.star ((P.limit s).T.star V) = V := by
      obtain ⟨V,rfl⟩ := B.onto V
      rw [B.star, B.star]
      exact (null_iff B _ _).1 ((l.refl s).star_star V)
    have sv := starVariation l c ch words odd cons ward real (currentStar_of_mirror mir) s e
    obtain ⟨mx,der⟩ := tr s e
    have z := (ChargeSquare.all_square l c ch named dims (ChargeSquare.rotation_part fr)
      sp s e (ca s e) mx der).2
    have a := polarize (sp s e) z
    obtain ⟨q, i, ω, hq, hi, hw, L⟩ := exists_local l c ch words s
    have w := ward s B.onto e q i ω hq hi hw
    exact ⟨a, barred (sp s e) sv ss a, mx, der_der L, fun α => var_der L (w α).2⟩
  have sc := chargeScale_of_act l c ch named dims sp ca la act
  exact ⟨cv, cs, sp, la, supercharges_of_leaves (fieldOperators_of_leaves l c ch)
    (lorentzRestored_of_leaves l c ch) sc la sp ca⟩

end MassScalar

#print axioms MassScalar.spin_of_reduced
#print axioms MassScalar.early_algebra
