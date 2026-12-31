import ChargeSquare.Supply

/-! Recover the precise square requested by the lattice programme. The two chiralities first meet in the mixed Ward relation. -/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace
open GoT GoT.Theory LatticeGap LatticeDag

namespace ChargeSquare

open LatticeGap.Xi LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Action LatticeDag.NameList
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {E : Euclid P}

/-- The square vanishes on the smooth domain and on every label. The rotation
comparison used here must be proved before appealing to this result. No charge
limit or shell estimate from the short-distance frame is required. -/
theorem programme_square (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E)
    (words : SeparatedWords P E) (odd : Energy.OddCurrents P) (ward : EuclideanWard P)
    (real : ChargeWitness.WardAtRealTime) {n : Names} (named : Named P n)
    (closed : ChargesFromLabels) (tc : TotalFromCharge) (dims : NameDims n)
    (mir : Action.MirrorNames P) (sup : Supplied P) (stress : StressWard P)
    (spin : CurrentSpinHalf P) (half : HalfMultiplet P)
    (frame : RotationComparison P) :
    ∀ s, EnergyZero (P.limit s).T →
      (P.limit s).T.Q 0 ^ 2 = 0 ∧ ∀ V, (P.limit s).T.δ 0 ((P.limit s).T.δ 0 V) = 0 := by
  intro s e
  have cons := currentConserved_of_ward l c chosen words ward stress
  obtain ⟨_,cv,_⟩ := multiplet_of_half l c chosen words odd cons ward real named dims half mir sup
  have cs := current_spin l c chosen mir spin
  have sp := chargeSpin_of_ward l c chosen words ward cs
  obtain ⟨mx,der⟩ := translations l c chosen words ward stress cs sp cv s e
  have ca := implement l c chosen words odd cons ward real (currentStar_of_mirror mir) closed tc sup sp s e mx
  exact all_square l c chosen named dims frame sp s e ca mx der

theorem original (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E)
    (words : SeparatedWords P E) (odd : Energy.OddCurrents P) (ward : EuclideanWard P)
    (real : ChargeWitness.WardAtRealTime) {n : Names} (named : Named P n)
    (closed : ChargesFromLabels) (tc : TotalFromCharge) (dims : NameDims n)
    (mir : Action.MirrorNames P) (sup : Supplied P) (stress : StressWard P)
    (spin : CurrentSpinHalf P) (half : HalfMultiplet P)
    (frame : RotationComparison P) : RSquareHalf P :=
  fun s e μ => (programme_square l c chosen words odd ward real named closed tc dims mir sup
    stress spin half frame s e).2 ((P.limit s).T.R μ)

end ChargeSquare

#print axioms ChargeSquare.programme_square
#print axioms ChargeSquare.original
