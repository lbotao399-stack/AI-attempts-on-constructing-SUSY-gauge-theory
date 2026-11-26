-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Push

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson MeasureTheory Filter
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {c f : Side} {S : StepData c f} {G : Gauge} {β : ℝ}

/-- An outgoing bounded gauge mark pulls back through the October density,
    retaining an arbitrary integrable incoming Banach-valued source. -/
theorem marked_push_integral [CompleteSpace X] (h : S.IsKernel β G) (F : Config G f → X)
    (hf : Integrable F (prior G f)) (φ : Config G c → ℝ)
    (hm : Measurable φ) {C : ℝ} (hb : ∀ V, ‖φ V‖ ≤ C) :
    (∫ V, φ V • S.push β F V ∂prior G c) =
      ∫ U, (∫ V, φ V * S.density β U V ∂prior G c) • F U ∂prior G f := by
  letI : IsProbabilityMeasure (prior G c) := by infer_instance
  letI : IsProbabilityMeasure (prior G f) := by infer_instance
  letI : IsFiniteMeasure (prior G c) := by infer_instance
  letI : IsFiniteMeasure (prior G f) := by infer_instance
  letI : SigmaFinite (prior G c) := IsFiniteMeasure.toSigmaFinite _
  letI : SigmaFinite (prior G f) := IsFiniteMeasure.toSigmaFinite _
  have joint := YM.RG.StepData.push_integrand h F hf
  have marked : Integrable (fun p : Config G f × Config G c =>
      φ p.2 • (S.density β p.1 p.2 • F p.1)) ((prior G f).prod (prior G c)) := by
    exact joint.bdd_smul C (hm.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall (fun p => hb p.2))
  unfold StepData.push
  simp_rw [← integral_smul]
  rw [← integral_integral_swap (μ := prior G f) (ν := prior G c)
    (f := fun U V => φ V • (S.density β U V • F U)) marked]
  simp_rw [smul_smul, integral_smul_const]

theorem recovered_push_integral [CompleteSpace X] (h : S.IsKernel β G) (F : Config G f → X)
    (hf : Integrable F (prior G f)) :
    (∫ V, S.push β F V ∂prior G c) = ∫ U, F U ∂prior G f := by
  have p := marked_push_integral h F hf (fun _ => (1 : ℝ)) measurable_const
    (C := 1) (fun _ => by simp)
  simpa only [one_smul, one_mul, h.total] using p

#print axioms marked_push_integral
#print axioms recovered_push_integral
end OctoberRecovery
