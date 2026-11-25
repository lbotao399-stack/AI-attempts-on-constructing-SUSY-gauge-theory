-- SPDX-License-Identifier: Apache-2.0
import OctoberFiniteLoopSum

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Bloch YM.Lattice YM.Wilson YM.RG YM.Precision YM.Exterior YM.Stationary
open YM.WilsonStartup.Design YM.Push.Uniform

/-- On the real torus the regulator denominator has the sharp mass floor. -/
theorem bare_cinder_coupon {G : Gauge} {μ : ℝ} (hμ : 0 < μ) {k : Momentum}
    (realK : star k = k) :
    vflux ((cinder G μ).coupon k) ≤ (μ ^ 2)⁻¹ := by
  have actual := crumbly (G:=G) (μ:=μ) (σ:=1) zero_lt_one k
    (Work.F07.realStrip _ zero_lt_one realK)
  have positive : Stable ((cinder G μ).tab k) (μ ^ 2) := by
    intro x
    rw [actual, Matrix.smul_mulVec, Matrix.one_mulVec, slug_scale]
    apply mul_le_mul_of_nonneg_right _ (slug_nonneg _)
    have h : soda μ k = ((pebWeight k μ : ℝ) : ℂ) := by
      unfold soda pebWeight
      rw [stone_real realK]
      push_cast
      rfl
    rw [h, Complex.norm_real, Real.norm_of_nonneg (peb_pos k hμ).le]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact positive.bill (sq_pos_of_pos hμ)

/-- Both outer inverse symbols on the fixed bare Wilson jar have dimension-independent
real Euclidean operator-norm bound 1024/mu². -/
theorem bare_final_coupons {G : Gauge} {H : Jar G} {σ A μ : ℝ}
    (hσ : 0 < σ) (fees : H.fees σ A) (bare : H.grey)
    (hμ : 0 < μ) (small : μ ≤ 1) {k : Momentum} (realK : star k = k) :
    vflux ((massif G μ H.cast).coupon k) ≤ (2:ℝ)^10 / μ^2 ∧
    vflux ((coring G μ).coupon k) ≤ (2:ℝ)^10 / μ^2 := by
  let η := min σ (μ * (1/128:ℝ))
  have ηpos : 0 < η := lt_min hσ (by positivity)
  have kη := Work.F07.realStrip _ ηpos realK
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
  have v := massifTabs (fees.live.mono (min_le_left ..)) walentes (fun i => ticket (walent i))
    hR (floor 1) (fun i => floor (walent i)) (attached firstClip) (fun _ => top_sworn firstClip (by rfl))
    metric hμ small (min_le_right ..) ηpos k kη
  have g := flakeTabs (G:=G) hμ small k
    (Work.F07.realStrip _ (by positivity : 0 < μ*(1/128:ℝ)) realK)
  have flux {α : Type} [Fintype α] [DecidableEq α] {M : CompM α α}
      (gap : Stable M ((1/(2:ℝ)^10)*pebWeight k μ)) : vflux M⁻¹ ≤ (2:ℝ)^10 / μ^2 := by
    have lower : (1/(2:ℝ)^10)*μ^2 ≤ (1/(2:ℝ)^10)*pebWeight k μ :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)
    convert (gap.mono lower).bill (by positivity) using 1
    field_simp
  constructor
  · change vflux (((massif G μ H.cast).tab k)⁻¹) ≤ _
    rw [v]
    apply flux
    apply stable_real
    intro x
    simpa using dais_floor realK firstClip (bed firstClip) hμ x metric ηpos floor zero_lt_one
  · change vflux (((coring G μ).tab k)⁻¹) ≤ _
    rw [g]
    exact flux (stable_real (fun x => throne_floor x realK hμ))

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.bare_cinder_coupon
#print axioms OctoberRecovery.Stationary.bare_final_coupons
