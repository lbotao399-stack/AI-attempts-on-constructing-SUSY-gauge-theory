import ChargeSquare.Mixed
import ChargeSquare.Rotation

/-! Construct the action from mixed labels, total variation and the given witnesses. -/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace
open GoT GoT.Theory LatticeGap LatticeDag

namespace ChargeSquare

open LatticeGap.Xi LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Action LatticeDag.NameList
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {E : Euclid P}

theorem implement (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E)
    (words : SeparatedWords P E) (odd : Energy.OddCurrents P) (cons : CurrentConserved P)
    (ward : EuclideanWard P) (real : ChargeWitness.WardAtRealTime) (cs : CurrentStar P)
    (closed : ChargesFromLabels) (tc : TotalFromCharge) (sup : Supplied P)
    (sp : ChargeSpin P) (s : Selection P.R) (e0 : EnergyZero (P.limit s).T)
    (mx : MixedAt (P.limit s).T) : ChargeActionT (P.limit s).T := by
  have sv := starVariation l c chosen words odd cons ward real cs
  have B := built l c chosen s
  have ss (V) : (P.limit s).T.star ((P.limit s).T.star V) = V := by
    obtain ⟨V, rfl⟩ := B.onto V
    rw [B.star, B.star]
    exact (null_iff B _ _).1 ((l.refl s).star_star V)
  have ps := par_star_of_built (l.rot s) B
  have t (α) := totalAtRealTime tc l c chosen words odd cons ward real cs s e0 α
  exact sup.charges s (closed _ B.fields B.relativity (mixtureInjective_of_leaves l c chosen s)
    (fun α V => ⟨par_δ (sp s e0) α V, par_δb (sp s e0) α V⟩) mx (sv s e0)
    fun α w hw => ⟨t α w hw, total_mirror B.fields ss ps (sv s e0 α) (t α) w hw⟩)

theorem all_square (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    {n : Names} (named : Named P n) (dims : NameDims n)
    (frame : RotationComparison P)
    (sp : ChargeSpin P) (s : Selection P.R) (e : EnergyZero (P.limit s).T)
    (ca : ChargeActionT (P.limit s).T) (mx : MixedAt (P.limit s).T)
    (der : ∀ μ V, (P.limit s).T.δ 0 ((P.limit s).T.der μ V) =
      (P.limit s).T.der μ ((P.limit s).T.δ 0 V)) :
    (P.limit s).T.Q 0 ^ 2 = 0 ∧ ∀ V, (P.limit s).T.δ 0 ((P.limit s).T.δ 0 V) = 0 := by
  have B := built l c ch s
  have h := frame s e B.rotations
  have d := (dims_of_names B (named s) dims).2.2
  have z := operator_square B.fields B.spaces B.rotations (torus_part h) (sp s e) ca
    (fun k V hk => (d 0 k V hk).1) (mx 0 0) der
  exact ⟨z,label_square (mixtureInjective_of_leaves l c ch s) (sp s e) ca z⟩

end ChargeSquare

#print axioms ChargeSquare.implement
#print axioms ChargeSquare.all_square
