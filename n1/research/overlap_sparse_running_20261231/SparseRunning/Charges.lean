import SparseRunning.Anomaly
import LatticeDag.Split.Charges.Halves

/-! Retain the original seven charge clauses. This specializes NameList.chargeLeaves_of_core at its scalar test, without producing a logarithmic asymptotic from the sparse hypothesis. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap ComplexConjugate
open GoT GoT.Theory LatticeGap LatticeGap.Xi
open LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Action LatticeDag.Decay LatticeDag.RingSplit
open LatticeDag.NameList Complex Matrix
open scoped InnerProductSpace
namespace SparseRunning

variable {P : Programme} {E : Euclid P}

structure Ready (P : Programme) : Prop where
  scale : Charges.ChargeScale P
  algebra : Charges.LabelAlgebra P
  spin : Charges.ChargeSpin P
  action : Charges.ChargeAction P
  chiral : Charges.ChiralLabels P
  variations : Charges.CurrentVariations P
  reflection : Charges.Reflection P
  exclusion : NoTraceCancellation P

structure Core (P : Programme) (n : Names) : Prop where
  -- names and choices
  dims : NameDims n
  mirror : MirrorNames n
  supplied : Supplied P
  -- the flux identity of the notes
  stress : StressWard P
  spin : CurrentSpinHalf P
  square : RSquareHalf P
  half : HalfMultiplet P
  act : ChargesAct P
  -- the running of the coupling
  small : SmallCluster P
  running : ProbeWitness P

theorem assemble_charges (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) {D : BoundsSplit.Notes P.tr} {X : Xi.Auxiliary P}
    (ad : AdjointIsReflection E D) (re : OneMap.Renorm X D) {n : Names}
    (words : SeparatedWords P E) (odd : Energy.OddCurrents P) (ward : EuclideanWard P) (real : ChargeWitness.WardAtRealTime) (named : Named P n)
    (closed : ChargesFromLabels) (tc : TotalFromCharge) (dil : Flow.LinearDilation) (parity : OneMap.ParityOfLabels P) (expand : RingSplit.ExpansionBound P) (h : Core P n) :
    Ready P := by
  have mir := mirrorNames_of_list l c chosen ad re named h.mirror
  have cons := currentConserved_of_ward l c chosen words ward h.stress
  obtain ⟨ch, cv, rf⟩ := multiplet_of_half l c chosen words odd cons ward real named h.dims h.half mir h.supplied
  have sv := starVariation l c chosen words odd cons ward real (currentStar_of_mirror mir)
  have spin : CurrentSpin P := fun s e => currentSpin_mirror (mir s e) (fun A C V => by
    have B := built l c chosen s
    obtain ⟨V, rfl⟩ := B.onto V
    rw [B.rot, B.star, B.star, B.rot]
    exact (null_iff B _ _).1 ((l.rot s).star_rot (conjM C) (conjM A) A C (by ext; simp [conjM]) (by ext; simp [conjM]) V)) (h.spin s e)
  have sp := chargeSpin_of_ward l c chosen words ward spin
  have square : RSquare P := fun s e => square_mirror (mir s e) (sp s e) (sv s e) (ch s e).R_vector (square_of_half (sp s e) (ch s e).R_vector (h.square s e))
  have la := labelAlgebra_of_ward l c chosen words ward h.stress spin square ch cv
  have ca : ChargeAction P := by
    intro s e0
    have B := built l c chosen s
    have ss (V) : (P.limit s).T.star ((P.limit s).T.star V) = V := by
      obtain ⟨V, rfl⟩ := B.onto V
      rw [B.star, B.star]; exact (null_iff B _ _).1 ((l.refl s).star_star V)
    have ps := par_star_of_built (l.rot s) B
    have t (α) := totalAtRealTime tc l c chosen words odd cons ward real (currentStar_of_mirror mir) s e0 α
    exact h.supplied.charges s (closed _ B.fields B.relativity (mixtureInjective_of_leaves l c chosen s)
      (fun α V => ⟨Charges.par_δ (sp s e0) α V, Charges.par_δb (sp s e0) α V⟩) (la s e0).mixed (sv s e0)
      fun α w hw => ⟨t α w hw, total_mirror B.fields ss ps (sv s e0 α) (t α) w hw⟩)
  have sc := chargeScale_of_act l c chosen named h.dims sp ca la h.act
  have act := Flow.dilationAct_of_linear dil l c chosen words cons parity sc la sp ch cv expand h.stress
  exact ⟨sc, la, sp, ca, ch, cv, rf, exclusion_of_act l c chosen words cons sp ca la ch cv h.act act h.small h.running⟩

end SparseRunning

#print axioms SparseRunning.assemble_charges
