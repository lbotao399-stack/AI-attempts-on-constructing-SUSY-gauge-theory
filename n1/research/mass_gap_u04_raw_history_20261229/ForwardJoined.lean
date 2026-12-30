import XuGap.ForwardFormula

/-!
# The bounded native repair read integrated against a whole earlier law

The output test may depend on the prefix as well as the new read.
Joint measurability is checked on the sampled variables.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.OriginalCompleteRawJointMeasure851
open XuGap.ActualRepairInstructionJoint948
open XuGap.ActualStationaryCompleteRepairRead944
namespace XuGap.Forward

variable {n m : ℕ} {S O : Type} [MeasurableSpace S] {A B T K : Type}
    [Fintype A] [Fintype B] [Fintype T] [Fintype K] {y : ℝ}
    [MeasurableSpace (OriginalWholeTag944 m A B T)]
    [MeasurableSingletonClass (OriginalWholeTag944 m A B T)]
    (D : CompleteRawStep (n := n) (m := m) (A := A) (B := B) (T := T) (K := K) S O y)
    {C : Type} [Fintype C] [DecidableEq C] (len : C → ℕ)
    {Aux G X : Type} [Fintype Aux] [DecidableEq Aux] [Fintype G] [Fintype X]
    [MeasurableSpace G] [MeasurableSingletonClass G] [Nonempty G]

def observe (F : S → O → Repair len Aux G X → ℂ)
    (z : (S × WholeSample m A B T K) × Repair len Aux G X) : ℂ :=
  evaluated D len (F z.1.1) z.1.1 (z.1.2,z.2)

def previous (F : S → O → Repair len Aux G X → ℂ) (x : S) : ℂ :=
  completeRepairRead D len (fun o q l g t => F x o (q,l,g,t)) x

variable {D} (P : Policy D) (hl : ∀ c, 2 ≤ len c)
    {F : S → O → Repair len Aux G X → ℂ} {M : ℝ}
    (hf : Measurable (observe D len F)) (hb : ∀ z, ‖observe D len F z‖ ≤ M)
include P hl hf hb

theorem Policy.local_read (x : S) :
    (∫ z, observe D len F z ∂(rawStep D (Measure.dirac x)).prod (auxiliaryLaw len Aux G X)) =
      previous D len F x := by
  haveI := auxiliary_probability len Aux G X hl
  have hm := hold_measurable (Y := Repair len Aux G X) (WholeSample m A B T K) x
  rw [P.hold,integral_map hm.aemeasurable hf.aestronglyMeasurable]
  have hg : Measurable (evaluated D len (F x) x) := hf.comp hm
  have hb' : ∀ z, ‖evaluated D len (F x) x z‖ ≤ M := fun z => hb ((x,z.1),z.2)
  exact P.complete_signed len x hl hg hb'

theorem Policy.joined :
    Measurable (previous D len F) ∧ (∀ x, ‖previous D len F x‖ ≤ M) ∧
    ∀ μ : Measure S, IsFiniteMeasure μ →
      (∫ z, observe D len F z ∂(rawStep D μ).prod (auxiliaryLaw len Aux G X)) =
      ∫ x, previous D len F x ∂μ := by
  haveI := auxiliary_probability len Aux G X hl
  exact (P.suffix.follow (suffix_draw (auxiliaryLaw len Aux G X))).formula hf hb
    (P.local_read len hl hf hb)

#print axioms XuGap.Forward.observe
#print axioms XuGap.Forward.previous
#print axioms XuGap.Forward.Policy.local_read
#print axioms XuGap.Forward.Policy.joined

end XuGap.Forward
