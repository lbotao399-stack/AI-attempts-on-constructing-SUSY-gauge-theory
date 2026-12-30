import XuGap.ForwardJoined
import XuGap.ForwardCost

/-!
# Integrating the same signed test against the original positive weights
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.OriginalCompleteRawJointMeasure851
namespace XuGap.Forward

variable {S V : Type} [MeasurableSpace S] [MeasurableSpace V]
    (r : XuGap.ActualU1FiniteRegulator) (H : Law r.geometry.n S)
    (Y : Output r.geometry.n S)

theorem envelope_draw (mass : ℝ) (ν : Measure V) [IsProbabilityMeasure ν] :
    envelope r (H.draw ν) (Y.read Prod.fst measurable_fst) mass =
      (envelope r H Y mass).prod ν :=
  (prod_withDensity_left (full_density_measurable r H Y mass)).symm

variable {n m : ℕ} {O A B T K : Type}
    [Fintype A] [Fintype B] [Fintype T] [Fintype K] {y : ℝ}
    [MeasurableSpace (OriginalWholeTag944 m A B T)]
    [MeasurableSingletonClass (OriginalWholeTag944 m A B T)]
    {D : CompleteRawStep (n := n) (m := m) (A := A) (B := B) (T := T) (K := K) S O y}
    {C : Type} [Fintype C] [DecidableEq C] (len : C → ℕ)
    {Aux G X : Type} [Fintype Aux] [DecidableEq Aux] [Fintype G] [Fintype X]
    [MeasurableSpace G] [MeasurableSingletonClass G] [Nonempty G]
    (P : Policy D) (hl : ∀ c, 2 ≤ len c)
    {F : S → O → Repair len Aux G X → ℂ} {M : ℝ}
    (hf : Measurable (observe D len F)) (hb : ∀ z, ‖observe D len F z‖ ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
include ht ht' hf hb

theorem Policy.sea_read :
    (∫ z, observe D len F z ∂sea r ((H.raw D P).repair len Aux G X hl) t) =
      ∫ s, previous D len F s ∂sea r H t := by
  haveI := sea_probability r H ht ht'
  haveI := auxiliary_probability len Aux G X hl
  let ν := auxiliaryLaw len Aux G X
  have h : sea r ((H.raw D P).repair len Aux G X hl) t = (rawStep D (sea r H t)).prod ν := by
    change sea r ((H.raw D P).draw ν) t = _
    rw [sea_draw,sea_raw]
    rfl
  rw [h]
  exact (P.joined len hl hf hb).2.2 _ inferInstance

theorem Policy.envelope_read :
    (∫ z, observe D len F z ∂envelope r ((H.raw D P).repair len Aux G X hl)
      ((Y.read Prod.fst measurable_fst).read Prod.fst measurable_fst) t) =
      ∫ s, previous D len F s ∂envelope r H Y t := by
  haveI := envelope_finite r H Y ht ht'
  haveI := auxiliary_probability len Aux G X hl
  let ν := auxiliaryLaw len Aux G X
  let Z : Output r.geometry.n (S × WholeSample m A B T K) := Y.read Prod.fst measurable_fst
  have h : envelope r ((H.raw D P).repair len Aux G X hl)
      (Z.read Prod.fst measurable_fst) t = (rawStep D (envelope r H Y t)).prod ν := by
    change envelope r ((H.raw D P).draw ν) (Z.read Prod.fst measurable_fst) t = _
    rw [envelope_draw]
    unfold Z
    rw [envelope_raw]
  rw [h]
  exact (P.joined len hl hf hb).2.2 _ inferInstance

#print axioms XuGap.Forward.envelope_draw
#print axioms XuGap.Forward.Policy.sea_read
#print axioms XuGap.Forward.Policy.envelope_read

end XuGap.Forward
