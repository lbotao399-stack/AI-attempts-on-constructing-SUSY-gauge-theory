import XuGap.ForwardSigned
import XuGap.ForwardMatch
import XuGap.ActualStationaryCompleteRepairRead944

/-!
# Joint read of the actual raw step and its fresh repair sample
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
open XuGap.ActualFiniteSU2OverlapU01 (Site Link Config SU2 gaugeHaar)
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualStationaryCompleteRawBoundedRead944
open XuGap.OriginalCompleteRawJointMeasure851
open XuGap.ActualRepairInstructionJoint948
open XuGap.ActualStationaryCompleteRepairRead944
namespace XuGap.Forward

theorem right_bounded {Y V : Type} [MeasurableSpace Y] [MeasurableSpace V]
    (ν : Measure V) [IsProbabilityMeasure ν] {f : Y × V → ℂ} {M : ℝ}
    (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ M) :
    Measurable (fun y => ∫ v, f (y,v) ∂ν) ∧ ∀ y, ‖∫ v, f (y,v) ∂ν‖ ≤ M := by
  refine ⟨(hf.stronglyMeasurable.integral_prod_right').measurable,fun y => ?_⟩
  exact (norm_integral_le_of_norm_le_const
    (Filter.Eventually.of_forall fun v => hb (y,v))).trans (by rw [measureReal_univ_eq_one,mul_one])

variable {n m : ℕ} {S O : Type} [MeasurableSpace S] {A B T K : Type}
    [Fintype A] [Fintype B] [Fintype T] [Fintype K] {y : ℝ}
    [MeasurableSpace (OriginalWholeTag944 m A B T)]
    [MeasurableSingletonClass (OriginalWholeTag944 m A B T)]
    (D : CompleteRawStep (n := n) (m := m) (A := A) (B := B) (T := T) (K := K) S O y)
variable {C : Type} [Fintype C] [DecidableEq C] (len : C → ℕ)
    {Aux G X : Type} [Fintype Aux] [DecidableEq Aux] [Fintype G] [Fintype X]
    [MeasurableSpace G] [MeasurableSingletonClass G] [Nonempty G]

def evaluated (F : O → Repair len Aux G X → ℂ) (x : S)
    (p : WholeSample m A B T K × Repair len Aux G X) : ℂ :=
  F (D.out x p.1.1 p.1.2) p.2

variable {D} (P : Policy D)
include P

theorem Policy.complete_signed (x : S) (hl : ∀ c, 2 ≤ len c)
    {F : O → Repair len Aux G X → ℂ} {M : ℝ}
    (hf : Measurable (evaluated D len F x)) (hb : ∀ p, ‖evaluated D len F x p‖ ≤ M) :
    (∫ p, evaluated D len F x p ∂(conditional D x).prod (auxiliaryLaw len Aux G X)) =
      completeRepairRead D len (fun o q m g t => F o (q,m,g,t)) x := by
  haveI := P.conditional_probability x
  haveI := auxiliary_probability len Aux G X hl
  rw [integral_prod _ (bounded_integral _ hf hb)]
  obtain ⟨h1,h2⟩ := right_bounded (auxiliaryLaw len Aux G X) hf hb
  have he : (fun z => ∫ a, evaluated D len F x (z,a) ∂auxiliaryLaw len Aux G X) =
      (fun z : WholeSample m A B T K =>
        repairAuxRead len (fun q m g t => F (D.out x z.1 z.2) (q,m,g,t))) := by
    funext z
    exact auxiliary_integral len hl (hf.comp (measurable_const.prodMk measurable_id))
      (fun a => hb (z,a))
  rw [he] at h1 ⊢
  have h3 : ∀ z : WholeSample m A B T K,
      ‖repairAuxRead len (fun q m g t => F (D.out x z.1 z.2) (q,m,g,t))‖ ≤ M := by
    intro z
    rw [← congrFun he z]
    exact h2 z
  exact P.original_signed x
    (F := fun o => repairAuxRead len (fun q m g t => F o (q,m,g,t))) h1
    (fun R V => h3 (R,V))

#print axioms XuGap.Forward.right_bounded
#print axioms XuGap.Forward.evaluated
#print axioms XuGap.Forward.Policy.complete_signed

end XuGap.Forward
