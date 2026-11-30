-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Push
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson

/-- At a specified output the October bond tags can be summed locally,
    keeping the same site tag in all incident factors. -/
theorem density_sum_site_tags {c f : Side} {G : Gauge} (S : StepData c f)
    (β : ℝ) (U : Config G f) (V : Config G c) :
    S.density β U V =
      ∑ t : S.SitesChoice,
        (∏ x, S.patch.frameMass S.kernel (expandAt (S.ratio.embed x) U) (t x)) *
        ∏ e, ∑ r : S.patch.Points,
          S.patch.predictorMass S.kernel (S.connector U t e) r *
          ((S.penaltyZ β G)⁻¹ * S.penaltyWeight β
            (V e * (S.patch.predict S.kernel (S.connector U t e) r)⁻¹)) := by
  classical
  unfold StepData.density StepData.likelihood StepData.noise StepData.prediction
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Finset.prod_mul_distrib, mul_assoc]

/-- The last term traverses the two cut supports three times after compression. -/
theorem two_face_resolvent {R : Type*} [Ring R] (g g₀ gA gB a b : R)
    (h₁ : g = gB - gB*a*g) (h₂ : g = gA - g*b*gA)
    (h₃ : gB = (1-gB*b)*g₀) :
    g = (1-gB*b)*g₀*(1-a*gA) + gB*a*g*b*gA := by
  calc
    g = gB - gB*a*(gA-g*b*gA) := h₁.trans (congrArg (fun v => gB-gB*a*v) h₂)
    _ = gB*(1-a*gA) + gB*a*g*b*gA := by noncomm_ring
    _ = _ := congrArg (fun v => v*(1-a*gA) + gB*a*g*b*gA) h₃

#print axioms density_sum_site_tags
#print axioms two_face_resolvent
end OctoberRecovery
