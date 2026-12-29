import XuGap.Sprint01LinkFlow

/-!
# Separated Ward balance from a genuine two-end Haar translation

The analytic input controls the compact link variation locally at
the origin, at each fixed mass. It does not postulate either zero
integral or any relative coefficient between the two or four slots.
-/
noncomputable section
namespace XuGap.Sprint01
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01

variable {Ω : Type} [MeasurableSpace Ω]

structure LocalControl (μ : Measure Ω) (F : ℝ → Ω → ℂ) (G : Ω → ℂ) : Prop where
  measurable : ∀ᶠ t in 𝓝 (0:ℝ), AEStronglyMeasurable (F t) μ
  base : Integrable (F 0) μ
  tangent : AEStronglyMeasurable G μ
  lip : ∃ ε : ℝ, 0 < ε ∧ ∃ b : Ω → ℝ, Integrable b μ ∧
    ∀ᵐ u ∂μ, LipschitzOnWith (Real.nnabs (b u)) (fun t => F t u) (Metric.ball 0 ε)

theorem controlledDerivative {μ : Measure Ω} {F : ℝ → Ω → ℂ} {G : Ω → ℂ}
    (h : LocalControl μ F G) (d : ∀ᵐ u ∂μ, HasDerivAt (fun t => F t u) (G u) 0) :
    Integrable G μ ∧ HasDerivAt (fun t => ∫ u, F t u ∂μ) (∫ u, G u ∂μ) 0 := by
  obtain ⟨ε, he, b, hb, hl⟩ := h.lip
  exact hasDerivAt_integral_of_dominated_loc_of_lip he h.measurable h.base h.tangent hl hb d

namespace Source
variable {r : XuGap.ActualU1FiniteRegulator} (a : Source r)

structure Flow (ν : Fin 4) (v : ℝ → SU2) : Prop where
  base : v 0 = 1
  admissible : ∀ᵐ U ∂linkMeasure r.geometry.n, a.AdmissibleAt (a.orbit ν v U)
  control : ∀ᶠ m in 𝓝 (0:ℝ),
    LocalControl (linkMeasure r.geometry.n) (a.moving ν v m) (a.ordered m)

theorem integratedFlow {ν : Fin 4} {v : ℝ → SU2} (h : a.Flow ν v) :
    ∀ᶠ m in 𝓝 (0:ℝ), Integrable (a.ordered m) (linkMeasure r.geometry.n) ∧
      (∫ U, a.ordered m U ∂linkMeasure r.geometry.n) = 0 := by
  filter_upwards [h.control] with m hm
  have d := controlledDerivative hm
    (h.admissible.mono (fun U hU => a.movingDerivative ν v h.base m U hU))
  refine ⟨d.1, d.2.unique ?_⟩
  simp_rw [movingIntegral]
  exact hasDerivAt_const _ _

/-- A local majorant for the mass dependence suffices. -/
theorem integratedPrime {ν : Fin 4} {v : ℝ → SU2} (h : a.Flow ν v) (hf : a.FiniteReads)
    (hl : ∃ ε : ℝ, 0 < ε ∧ ∃ b : r.gaugeConfig → ℝ, Integrable b (linkMeasure r.geometry.n) ∧
      ∀ᵐ U ∂linkMeasure r.geometry.n, LipschitzOnWith (Real.nnabs (b U))
        (fun m => a.ordered m U) (Metric.ball 0 ε)) :
    (∫ U, a.orderedPrime U ∂linkMeasure r.geometry.n) = 0 := by
  have hi := a.integratedFlow h
  have hr := a.readIdentities hf
  have hc : LocalControl (linkMeasure r.geometry.n) a.ordered a.orderedPrime :=
    ⟨hi.mono (fun _ hm => hm.1.aestronglyMeasurable), hr.1,
      hr.2.1.aestronglyMeasurable, hl⟩
  have hd (U : r.gaugeConfig) : HasDerivAt (fun m => a.ordered m U) (a.orderedPrime U) 0 :=
    (a.orderedJet U).2.differentiableAt.hasDerivAt
  apply (controlledDerivative hc (Eventually.of_forall hd)).2.unique
  exact (hasDerivAt_const _ _).congr_of_eventuallyEq (hi.mono fun _ hm => hm.2)

end Source
end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.LocalControl
#print axioms XuGap.Sprint01.controlledDerivative
#print axioms XuGap.Sprint01.Source.Flow
#print axioms XuGap.Sprint01.Source.integratedFlow
#print axioms XuGap.Sprint01.Source.integratedPrime
