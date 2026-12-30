import XuGap.ForwardRawSuffix
import XuGap.ForwardFactor

/-!
# Physical output, unchanged through the actual later conditional factors

The word was fixed before the new draw. The event may still observe
all newly sampled records and the retained prefix.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
open XuGap.ActualFiniteSU2OverlapU01 (Site Link Config SU2 gaugeHaar)
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualStationaryCompleteRawBoundedRead944
open XuGap.OriginalCompleteRawJointMeasure851
namespace XuGap.Forward

variable {n m : ℕ} {S O : Type} [MeasurableSpace S] {A B T K : Type}
    [Fintype A] [Fintype B] [Fintype T] [Fintype K] {y : ℝ}
    [MeasurableSpace (OriginalWholeTag944 m A B T)]
    [MeasurableSingletonClass (OriginalWholeTag944 m A B T)]
    (D : CompleteRawStep (n := n) (m := m) (A := A) (B := B) (T := T) (K := K) S O y)

variable {V X O' : Type} [MeasurableSpace V] [MeasurableSpace X]
    {r : XuGap.ActualU1FiniteRegulator} {seed : ℝ → Measure X}
    {H : Law r.geometry.n S} {Y : Output r.geometry.n S} {p : S → V}
    (D' : CompleteRawStep (n := n) (m := m) (A := A) (B := B) (T := T) (K := K) V O' y)

theorem Factor.raw (h : Factor r seed H Y p) (P : Policy D) (P' : Policy D')
    (hp : ReadsThrough D D' p) :
    Factor r seed (H.raw D P) (Y.read Prod.fst measurable_fst) (Prod.map p id) := by
  obtain ⟨F,hf,he⟩ := h.carried
  refine ⟨(h.measurable.comp measurable_fst).prodMk measurable_snd,h.finite,
    rawStep D' ∘ F,hf.follow P'.suffix,?_⟩
  intro mass hm hm'
  haveI : IsFiniteMeasure (H.μ.withDensity (fullDensity r H Y mass)) :=
    envelope_finite r H Y hm hm'
  rw [Function.comp_apply,← he mass hm hm']
  change ((rawStep D H.μ).withDensity (fun z => fullDensity r H Y mass z.1)).map
    (Prod.map p id) = rawStep D' ((H.μ.withDensity (fullDensity r H Y mass)).map p)
  exact hp.lift P P' H.μ (full_density_measurable r H Y mass)

variable {C : Type} [Fintype C] [DecidableEq C] (len : C → ℕ)
    (Aux G W : Type) [Fintype Aux] [DecidableEq Aux] [Fintype G] [Fintype W]
    [MeasurableSpace G] [MeasurableSingletonClass G] [Nonempty G]

theorem Factor.repair (h : Factor r seed H Y p) (hl : ∀ c, 2 ≤ len c) :
    Factor r seed (H.repair len Aux G W hl) (Y.read Prod.fst measurable_fst)
      (Prod.map p id) := by
  haveI := auxiliary_probability len Aux G W hl
  exact h.draw (auxiliaryLaw len Aux G W)

#print axioms XuGap.Forward.Factor.raw
#print axioms XuGap.Forward.Factor.repair

end XuGap.Forward
