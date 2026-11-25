-- SPDX-License-Identifier: Apache-2.0
import OctoberBareComplex
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Bloch YM.Lattice YM.Wilson YM.RG YM.Precision YM.Exterior YM.Stationary YM.Laurent

private theorem scalar_freezer {α : Type} [Fintype α] [DecidableEq α]
    {K : Momentum → CompM α α} {χ : Momentum → ℂ} {η b : ℝ}
    (hb : 0 < b) (identity : ∀ p ∈ strip η, K p = χ p • 1)
    (gap : ∀ p ∈ strip η, b ≤ ‖χ p‖) :
    Freezer (Slab.basic α) (Slab.basic α) K η b⁻¹ := by
  have hold (p : Momentum) (hp : p ∈ strip η) : Stable (K p) b := by
    intro v
    rw [identity p hp, Matrix.smul_mulVec, Matrix.one_mulVec, slug_scale]
    exact mul_le_mul_of_nonneg_right (gap p hp) (slug_nonneg _)
  exact ⟨fun p hp => (hold p hp).safe hb, fun p hp => basic_serial ((hold p hp).bill hb)⟩

theorem bare_complex_freezers {G : Gauge} {H : Jar G} {σ A η μ : ℝ}
    (hσ : 0 < σ) (fees : H.fees σ A) (bare : H.grey)
    (hμ : 0 < μ) (small : μ ≤ 1) (hησ : η ≤ σ) (hημ : η ≤ μ / 2^30) :
    Freezer (Slab.basic _) (Slab.basic _) (cinder G μ).tab η (2/μ^2) ∧
    Freezer (Slab.basic _) (Slab.basic _) (massif G μ H.cast).tab η (2^11/μ^2) ∧
    Freezer (Slab.basic _) (Slab.basic _) (coring G μ).tab η (2^11/μ^2) := by
  have hsmall : η ≤ μ * (1/128:ℝ) := hημ.trans (by linarith)
  have kstrip {p : Momentum} (hp : p ∈ strip η) : p ∈ strip (μ * (1/128:ℝ)) :=
    fun i => (hp i).trans_le hsmall
  have matching {p : Momentum} (hp : p ∈ strip η) :=
    bare_final_symbols hσ fees bare hμ small (k:=p) (fun i => (hp i).trans_le (le_min hησ hsmall))
  have gap (p : Momentum) (hp : p ∈ strip η) : μ^2 / 2^11 ≤ ‖throne μ p‖ := by
    apply le_trans _ (bare_throne_tube hμ small (fun i => (hp i).trans_le hημ))
    unfold pebWeight
    gcongr
    exact le_add_of_nonneg_left (sq_nonneg _)
  have scalar := scalar_freezer (K:=(cinder G μ).tab) (χ:=soda μ)
    (η:=η) (b:=μ^2/2) (by positivity)
    (fun p hp => crumbly (by positivity : 0 < μ*(1/128:ℝ)) p (kstrip hp))
    (fun p hp => (show μ^2/2 ≤ (1/2:ℝ)*pebWeight p μ by
      unfold pebWeight
      nlinarith only [sq_nonneg (shadeK p)]).trans (soda_safe_cube hμ small (kstrip hp)))
  have vector := scalar_freezer (by positivity : 0 < μ^2 / 2^11) (fun p hp => (matching hp).1) gap
  have ghost := scalar_freezer (by positivity : 0 < μ^2 / 2^11) (fun p hp => (matching hp).2) gap
  simpa only [inv_div] using And.intro scalar (And.intro vector ghost)

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.bare_complex_freezers
