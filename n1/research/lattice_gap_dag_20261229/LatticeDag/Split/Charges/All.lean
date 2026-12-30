import LatticeDag.Split.Charges.Running
import LatticeDag.Split.Charges.Half

/-!
# All leaves about the charges from the core leaves

This is also the check that nothing is circular: the premises are the core leaves, choices, and facts that `final_of_leaves` (`Root.lean`) has before
it uses any leaf of `ChargeLeaves`. The conclusion has the fields of `ChargeLeaves P` in the same order, with their present texts.
-/

noncomputable section

open LatticeGap LatticeGap.Xi

namespace LatticeDag.Action

open LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.Charges LatticeDag.Decay LatticeDag.WardLabels

/-- The new leaves. `ward` is the present leaf `EuclideanWard`; it stands in `Ordered.Leaves`. -/
structure CoreLeaves (P : Programme) (n : Names) : Prop where
  -- names and choices
  dims : NameDims n
  mirror : MirrorNames P
  supplied : Supplied P
  -- the flux identity of the notes
  stress : StressWard P
  total : TotalVariation P
  spin : CurrentSpin P
  square : RSquare P
  half : HalfMultiplet P
  act : ChargesAct P
  -- the running of the coupling
  dilation : DilationFlux P
  small : SmallCluster P
  running : RunningWitness P

theorem chargeLeaves_of_core {P : Programme} {E : Euclid P} {n : Names} (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E)
    (words : SeparatedWords P E) (odd : Energy.OddCurrents P) (ward : EuclideanWard P) (real : ChargeWitness.WardAtRealTime) (named : Named P n)
    (closed : ChargesFromLabels) (h : CoreLeaves P n) :
    ChargeScale P ∧ LabelAlgebra P ∧ ChargeSpin P ∧ ChargeAction P ∧ ChiralLabels P ∧ CurrentVariations P ∧ Reflection P ∧ PowerDecay P ∧ LogLower P := by
  have cons := currentConserved_of_ward l c chosen words ward h.stress
  obtain ⟨ch, cv, re⟩ := multiplet_of_half l c chosen words odd cons ward real named h.dims h.half h.mirror h.supplied
  have sp := chargeSpin_of_ward l c chosen words ward h.spin
  have la := labelAlgebra_of_ward l c chosen words ward h.stress h.spin h.square ch cv
  have ca := chargeAction_of_total l c chosen words odd cons sp la ward real closed h.total (currentStar_of_mirror h.mirror) h.supplied
  exact ⟨chargeScale_of_act l c chosen named h.dims sp ca la h.act, la, sp, ca, ch, cv, re,
    powerDecay_of_dilations l c chosen words cons sp ca la cv h.act h.dilation h.small h.running, logLower_of_running h.running⟩

end LatticeDag.Action
