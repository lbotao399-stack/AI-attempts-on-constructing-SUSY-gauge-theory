import Su2Iteration.Current
import Su2Construction.AxialTrace

/-! A physical test has a bounded Borel representative on the active set. Its extension elsewhere is used only under the original gauge factor. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
open ActualU2GaugeMass

variable {r : FixedRegulator} {μ : ℝ} {P : SourcePolynomial r}

def active (r : FixedRegulator) := {U : r.gaugeConfig | gaugeDensity r.beta U ≠ 0}

theorem active_set (r : FixedRegulator) : MeasurableSet (active r) :=
  (isOpen_ne_fun (gaugeDensity_continuous r.beta) continuous_const).measurableSet

theorem bounded_representative {f : r.gaugeConfig → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ U, gaugeDensity r.beta U ≠ 0 → ‖f U‖ ≤ C) :
    Bounded r.geometry.n ((active r).indicator f) := by
  refine ⟨hf.indicator (active_set r),C,hC,fun U => ?_⟩
  by_cases hu : U ∈ active r
  · rw [Set.indicator_of_mem hu]
    exact hb _ hu
  rw [Set.indicator_of_not_mem hu,norm_zero]
  exact hC

theorem representative (h : finiteTest r μ P) :
    ∃ Q : SourcePolynomial r, Observable r.geometry.n r.slots Q ∧ sameSource r P Q := by
  obtain ⟨_,h⟩ := h
  induction h with
  | zero => exact ⟨0,.const _,fun _ _ => rfl⟩
  | add _ _ a b =>
    obtain ⟨Q,hq,eq⟩ := a
    obtain ⟨R,hr,er⟩ := b
    exact ⟨Q+R,hq.add hr,fun U hU => congrArg₂ (· + ·) (eq U hU) (er U hU)⟩
  | agree e _ a =>
    obtain ⟨Q,hq,eq⟩ := a
    exact ⟨Q,hq,fun U hU => (e U hU).symm.trans (eq U hU)⟩
  | @word k c f C L hc hf hC hL bc bf =>
    let v : r.gaugeConfig → Fin k → Test r.slots :=
      fun U i j => (active r).indicator (fun X => f X i j) U
    have hv : Observable r.geometry.n r.slots (fun U => blade (v U)) := by
      apply observable_word
      intro i j
      apply bounded_representative (measurable_pi_iff.mp (measurable_pi_iff.mp hf i) j) (hL i)
      intro U hu
      exact (PiLp.norm_apply_le ((EuclideanSpace.equiv r.slots ℂ).symm (f U i)) j).trans
        (bf U hu i)
    refine ⟨insertion r ((active r).indicator c) v,.mulScalar
      (bounded_representative hc hC bc) hv,?_⟩
    intro U hu
    have hvu : v U = f U := by
      funext i j
      exact Set.indicator_of_mem (show U ∈ active r from hu) _
    rw [insertion,insertion,hvu,Set.indicator_of_mem (show U ∈ active r from hu)]

end XuGap.Su2Construction.Block
end
