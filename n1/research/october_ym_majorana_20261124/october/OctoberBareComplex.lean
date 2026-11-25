-- SPDX-License-Identifier: Apache-2.0
import OctoberBarePropagators

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Bloch YM.Lattice YM.Wilson YM.RG YM.Precision YM.Exterior YM.Stationary YM.Laurent
open YM.WilsonStartup.Design YM.Push.Uniform Metric
open scoped Matrix

/-- At startup the Wilson metric is the identity and the discrete Hodge sum is scalar,
including for complex Bloch momenta. -/
theorem bare_dais_scalar (G : Gauge) (μ : ℝ) (p : Momentum) :
    dais G μ (bed firstClip) p = throne μ p • 1 := by
  have phase : tessH G (bed firstClip) p = 1 := by
    unfold tessH
    change tintedLocal G ((spike 1).read p) = 1
    rw [spike_read, page_scalar]
    simp
  rw [dais, rug, phase, Matrix.mul_one, add_comm ((pageD G 1 (-p))ᵀ * _), kartel p 0,
    ← add_smul]
  rfl

/-- Both startup zero-field symbols are the same scalar, on the common analytic tube. -/
theorem bare_final_symbols {G : Gauge} {H : Jar G} {σ A μ : ℝ}
    (hσ : 0 < σ) (fees : H.fees σ A) (bare : H.grey)
    (hμ : 0 < μ) (small : μ ≤ 1) {k : Momentum}
    (hk : k ∈ strip (min σ (μ * (1/128:ℝ)))) :
    (massif G μ H.cast).tab k = throne μ k • 1 ∧
    (coring G μ).tab k = throne μ k • 1 := by
  let η := min σ (μ * (1/128:ℝ))
  have ηpos : 0 < η := lt_min hσ (by positivity)
  have floor := fun n => level firstClip (by rfl) n (le_refl 1) (le_refl 1)
  obtain ⟨B,_,bounds⟩ := bound_arbitrary firstClip G (by rfl) 1 zero_lt_one
  have hR := bounds B le_rfl 0 le_rfl
  have ticket (n : Side) : Ticket H.cast (fineFlare firstClip (top G firstClip) (m:=n)) := by
    have init : intended firstClip (top G firstClip) (m:=n) = WilsonQ G n := by
      funext x
      rw [intended, WilsonQ, main_top firstClip _ (by rfl)]
      simp [diff,bulk,firstClip]
    exact Jar.cast_book fees n (init ▸ bare n) hR
  have metric : (bed firstClip).metric.strip η 1 := spike_strip 1 1 η (by simp)
  refine ⟨?_, flakeTabs hμ small k (fun i => (hk i).trans_le (min_le_right ..))⟩
  rw [massifTabs (fees.live.mono (min_le_left ..)) walentes (fun i => ticket (walent i)) hR
    (floor 1) (fun i => floor (walent i)) (attached firstClip) (fun _ => top_sworn firstClip (by rfl))
    metric hμ small (min_le_right ..) ηpos k hk, bare_dais_scalar]

/-- Uniform complex mass gap for the scalar Wilson vector/ghost denominator.
The width is linear in the infrared mass. -/
theorem bare_throne_tube {μ : ℝ} (hμ : 0 < μ) (small : μ ≤ 1) {k : Momentum}
    (hk : k ∈ strip (μ / 2^30)) : pebWeight k μ / 2^11 ≤ ‖throne μ k‖ := by
  have hR : 0 < μ * (1/128:ℝ) := by positivity
  have close := ground_near hk
  have near : k ∈ ball (ground k) (μ * (1/128:ℝ) / 2) := by
    rw [mem_ball,dist_eq_norm]
    exact close.trans_le (by linarith)
  have hol (p : Momentum) (hp : p ∈ ball (ground k) (μ * (1/128:ℝ))) :
      DifferentiableAt ℂ (satin μ) p := by
    unfold satin damp
    refine DifferentiableAt.mul (differentiableAt_const _) (DifferentiableAt.pow ?_ _)
    refine DifferentiableAt.mul (differentiableAt_const _) (DifferentiableAt.inv (h:=soda μ) ?_
      (soda_glass hμ small (air_ride (ground_real _) hp)))
    unfold soda stone dotProduct Exterior.q
    fun_prop
  have cost := contour_cost hR hol (fun p hp => satin_prices hμ small
    (air_ride (ground_real _) hp)) near
  have slope : μ^2 * 2^9 / (μ * (1/128:ℝ) / 2) = 131072 * μ := by
    field_simp
    ring
  rw [slope] at cost
  have shift := shade_stone k (μ/2^30) close.le (by linarith)
  have regulator := cost.trans (mul_le_mul_of_nonneg_left close.le (by positivity))
  have variation : ‖throne μ k - throne μ (ground k)‖ ≤ pebWeight k μ / 2^11 := by
    rw [throne, throne, add_sub_add_comm]
    apply (norm_add_le ..).trans
    unfold pebWeight
    nlinarith only [shift,regulator,sq_nonneg (shadeK k - μ),sq_nonneg (shadeK k),sq_nonneg μ]
  have base := throne_pays (ground_real k) hμ
  have we : pebWeight (ground k) μ = pebWeight k μ := by unfold pebWeight shadeK; rw [ground_up]
  rw [we] at base
  have difference := norm_sub_norm_le (throne μ (ground k)) (throne μ k)
  rw [norm_sub_rev] at difference
  linarith

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.bare_dais_scalar
#print axioms OctoberRecovery.Stationary.bare_final_symbols
#print axioms OctoberRecovery.Stationary.bare_throne_tube
