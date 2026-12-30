import SelectedSector.Live
import SelectedSector.ClosedAlgebra

/-! The graph theorem holds pointwise on the same measurable set
of nontrivial pure sectors, before estimating any mass. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H W L Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ} {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)]
    [∀ l, InnerProductSpace ℂ (K l)] [∀ l, CompleteSpace (K l)]
    {T : ∀ l, JointSpectrum (K l)} {U : ∀ l, Raw (T l) W L}
    {A : Set Λ} (h : Live C U A)

def Live.registry (l : Λ) (hl : l ∈ A) : ActualRNU18Registry (T l) W L :=
  (U l).registry (h.eligible l hl) (h.odd l hl)

include h in
theorem Live.good (l : Λ) (hl : l ∈ A) :
    ActualSelectedFiberSource (U l).fields (U l).A.action (U l).a (U l).z :=
  actualRNSelectedGood (U l).fields (U l).A (U l).a (U l).z ((U l).bare (h.odd l hl))
    (fun i => words (U l).fields (C.r i)) (h.eligible l hl).dense (h.eligible l hl).word

theorem Live.pure (l : Λ) (hl : l ∈ A) (X : K l →L[ℂ] K l)
    (hx : GraphComm (T l).resolution.dense ((h.registry l hl).sector.fields.fields univ) X) :
    ∃ c : ℂ, X = c • 1 := (h.good l hl).pure X hx

theorem Live.same (l : Λ) (hl : l ∈ A) :
    (h.registry l hl).sector.fields = (U l).fields ∧
    (h.registry l hl).sector.action = (U l).A.action := ⟨rfl,rfl⟩

theorem Live.algebra [TopologicalSpace.SeparableSpace L] (l : Λ) (hl : l ∈ A) :
    ClosedAlgebra (h.registry l hl).sector :=
  closed_algebra _ (h.good l hl).oddState (h.good l hl).generator

#print axioms XuGap.SelectedSector.Live.registry
#print axioms XuGap.SelectedSector.Live.good
#print axioms XuGap.SelectedSector.Live.pure
#print axioms XuGap.SelectedSector.Live.same
#print axioms XuGap.SelectedSector.Live.algebra
end XuGap.SelectedSector
