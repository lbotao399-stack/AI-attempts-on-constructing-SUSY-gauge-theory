-- SPDX-License-Identifier: Apache-2.0
import YM.Wilson.Law
import Mathlib.Probability.Moments.Tilted
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.Lattice YM.Wilson MeasureTheory ProbabilityTheory Set
open scoped Topology

/-- Exponential tilt of the original product probability Haar, with its
    normalization equal to the October Wilson partition function. -/
theorem wilson_law_as_energy_tilt (G : Gauge) (n : Side) (β : ℝ) :
    law G n β = (prior G n).tilted (fun U => β*(-energy U)) := by
  simp_rw [show ∀ U : Config G n, β*(-energy U) = -β*energy U from fun _ => by ring]
  rfl

theorem wilson_energy_response (G : Gauge) (n : Side) (β : ℝ) :
    HasDerivAt (fun t => Real.log (partition G n t)) (-(∫ U, energy U ∂law G n β)) β ∧
    HasDerivAt (fun t => ∫ U, energy U ∂law G n t) (-variance energy (law G n β)) β := by
  let X := fun U : Config G n => -energy U
  let μ := prior G n
  have admissible (t : ℝ) : t ∈ interior (integrableExpSet X μ) := by
    have all : integrableExpSet X μ = Set.univ := by
      apply Set.eq_univ_of_forall
      intro t
      change Integrable (fun U : Config G n => Real.exp (t*(-energy U))) (prior G n)
      simp_rw [show ∀ U : Config G n, t*(-energy U) = -t*energy U from fun _ => by ring]
      exact bare_integrable t
    rw [all,interior_univ]; exact mem_univ _
  have actual (t : ℝ) : μ.tilted (fun U => t*X U) = law G n t := (wilson_law_as_energy_tilt G n t).symm
  have cumulant : cgf X μ = fun t => Real.log (partition G n t) := by
    funext t; simp only [cgf,mgf,X,μ,partition,bare,neg_mul,mul_neg]
  have first (t : ℝ) : deriv (cgf X μ) t = -(∫ U, energy U ∂law G n t) := by
    rw [← integral_tilted_mul_self (admissible t),actual]
    exact integral_neg _
  have second : deriv (deriv (cgf X μ)) β = variance energy (law G n β) := by
    have h := variance_tilted_mul (admissible β)
    rw [actual] at h
    simpa only [X,variance_fun_neg,iteratedDeriv_succ,iteratedDeriv_zero] using h.symm
  have regular := analyticAt_cgf (admissible β)
  constructor
  · rw [← cumulant,← first]
    exact regular.differentiableAt.hasDerivAt
  · have mean : (fun t => ∫ U, energy U ∂law G n t) = fun t => -deriv (cgf X μ) t := by
      funext t; rw [first,neg_neg]
    rw [mean,← second]
    exact regular.deriv.differentiableAt.hasDerivAt.neg

/-- The expectation of the original sum of all positive-face actions is
    antitone at every real bare inverse coupling on this fixed Wilson torus. -/
theorem wilson_mean_energy_antitone (G : Gauge) (n : Side) :
    Antitone (fun β => ∫ U, energy U ∂law G n β) :=
  antitone_of_hasDerivAt_nonpos (fun β => (wilson_energy_response G n β).2)
    (fun _ => neg_nonpos.mpr (variance_nonneg _ _))

end OctoberRecovery
#print axioms OctoberRecovery.wilson_law_as_energy_tilt
#print axioms OctoberRecovery.wilson_energy_response
#print axioms OctoberRecovery.wilson_mean_energy_antitone
