import PairedWords.NoiseKernel

/-! Add one more actual gauge draw after any previous shared history, with a Borel predictor depending on that history. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open XuGap.ActualU1GaugeAdmissionU01 TwistedVacuum
variable {n : ℕ} {β γ κ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {p q : Ω → ℝ} {e : ℝ}
variable {Q : Ω → Config n}

theorem next_measurable (hp : Density ν p) (hQ : Measurable Q) (b : ℝ) :
    AEStronglyMeasurable (nextLaw p (fun x => noise b (Q x))) (ν.prod (linkMeasure n)) := by
  have h : Measurable (fun w : Ω × Config n => (Q w.1,w.2)) :=
    (hQ.comp measurable_fst).prodMk measurable_snd
  have hk := (noise_cont (n := n) b).measurable.comp h
  exact (hp.finite.aestronglyMeasurable.comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_fst).mul hk.aestronglyMeasurable

theorem DrawPair.add_noise [SFinite ν] (h : DrawPair ν p q e)
    (hQ : Measurable Q) (hk : 0 ≤ κ) (β γ : ℝ) :
    DrawPair (ν.prod (linkMeasure n))
      (nextLaw p (fun x => noise (β*κ) (Q x)))
      (nextLaw q (fun x => noise (γ*κ) (Q x)))
      (e + 8 * κ * Fintype.card (Site n) * |β-γ|) := by
  haveI : SFinite (linkMeasure n) := by unfold linkMeasure; infer_instance
  exact h.next (fun x => compare_draws hk (Q x) β γ)
    (next_measurable h.left hQ _) (next_measurable h.right hQ _)

#print axioms PairedWords.next_measurable
#print axioms PairedWords.DrawPair.add_noise

end PairedWords
end
