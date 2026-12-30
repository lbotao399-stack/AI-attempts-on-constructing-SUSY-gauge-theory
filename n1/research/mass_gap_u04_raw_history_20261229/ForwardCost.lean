import XuGap.ForwardCompare
import XuGap.ForwardBudget

/-!
# A charge at the reference mass for every omitted flag

The charge is the integral of the full positive reading. Neither the
bare probability of the flag nor the normalized vacuum marginal may
replace it without a further estimate.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualStationaryCompleteRawBoundedRead944
open XuGap.OriginalCompleteRawJointMeasure851
namespace XuGap.Forward

variable {n m : ℕ} {S O : Type} [MeasurableSpace S] {A B T K : Type}
    [Fintype A] [Fintype B] [Fintype T] [Fintype K] {y : ℝ}
    [MeasurableSpace (OriginalWholeTag944 m A B T)]
    [MeasurableSingletonClass (OriginalWholeTag944 m A B T)]
    {D : CompleteRawStep (n := n) (m := m) (A := A) (B := B) (T := T) (K := K) S O y}

theorem envelope_raw (r : XuGap.ActualU1FiniteRegulator)
    (H : Law r.geometry.n S) (Y : Output r.geometry.n S) (P : Policy D) (mass : ℝ) :
    envelope r (H.raw D P) (Y.read Prod.fst measurable_fst) mass =
      rawStep D (envelope r H Y mass) := by
  let ν := wholeSampleMeasure m A B T K
  haveI : SFinite ν := by
    unfold ν wholeSampleMeasure
    infer_instance
  let b := wholeJointDensity D
  let a := fullDensity r H Y mass
  change ((H.μ.prod ν).withDensity b).withDensity (fun z => a z.1) =
    ((H.μ.withDensity a).prod ν).withDensity b
  exact past_density H.μ ν (a := a) (b := b) (full_density_measurable r H Y mass)
    P.joint_measurable

variable {V O' : Type} [MeasurableSpace V]
    {r : XuGap.ActualU1FiniteRegulator} {mass ε : ℝ}
    {H : Law r.geometry.n S} {Y : Output r.geometry.n S} {p : S → V}
    {D' : CompleteRawStep (n := n) (m := m) (A := A) (B := B) (T := T) (K := K) V O' y}

theorem Comparison.raw (h : Comparison r mass H Y p ε) (P : Policy D) (P' : Policy D')
    {E : Set V} (he : MeasurableSet E)
    (hp : ∀ s, p s ∉ E → conditional D s = conditional D' (p s)) :
    Comparison r mass (H.raw D P) (Y.read Prod.fst measurable_fst) (Prod.map p id)
      (ε + 2 * ∫ s in p ⁻¹' E, fullRead r H Y 0 s ∂H.μ) := by
  refine ⟨h.nonneg,h.le_one,(h.record.comp measurable_fst).prodMk measurable_snd,?_⟩
  haveI := envelope_finite r H Y h.nonneg h.le_one
  haveI := envelope_finite r H Y le_rfl zero_le_one
  have ha : DualBound ((envelope r H Y mass).map p) ((envelope r H Y 0).map p) ε :=
    h.estimate
  have hc := P.budget P' h.record he hp ha
  have heq : ((envelope r H Y 0).map p).real E = (envelope r H Y 0).real (p ⁻¹' E) := by
    rw [measureReal_def,Measure.map_apply h.record he,measureReal_def]
  rw [heq,envelope_event r H Y le_rfl zero_le_one _ (h.record he)] at hc
  rw [retain,retain,envelope_raw,envelope_raw]
  exact hc

variable {C : Type} [Fintype C] [DecidableEq C] (len : C → ℕ)
    (Aux G W : Type) [Fintype Aux] [DecidableEq Aux] [Fintype G] [Fintype W]
    [MeasurableSpace G] [MeasurableSingletonClass G] [Nonempty G]

theorem Comparison.repair (h : Comparison r mass H Y p ε) (hl : ∀ c, 2 ≤ len c) :
    Comparison r mass (H.repair len Aux G W hl) (Y.read Prod.fst measurable_fst)
      (Prod.map p id) ε := by
  haveI := auxiliary_probability len Aux G W hl
  exact h.draw (auxiliaryLaw len Aux G W)

#print axioms XuGap.Forward.envelope_raw
#print axioms XuGap.Forward.Comparison.raw
#print axioms XuGap.Forward.Comparison.repair

end XuGap.Forward
